import Langlands.Endoscopy.Weighted.RootOrbitDual

/-! # Dual projection from the complex onto a symmetric orbit torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootOrbitUnits
open Principal GroupScheme GroupScheme.TorusPointsTensorGalois LocalDuality Multiplicative
open _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [NormedField L] [Field K] [Algebra F L] [Algebra F K]
  {τ : Gal(L/F)} (hτ : Function.Involutive τ) (g : Gauge τ K) (S : OrbitTorus τ K)
  {W U' V' : Type*} [Group W] [CommGroup U'] [CommGroup V'] (p : W →* Gal(K/F))
  {D : TorusComplex W U' V'}

local notation "I" => L →ₐ[F] K
local notation "B" => geometricDual F K S.torus

namespace OrbitTorus

private def translate (σ : Gal(K/F)) (b : B) : B :=
  b.comp (torusAction F K S.torus σ⁻¹).toAddMonoidHom.toMultiplicative

private theorem translate_mul (σ δ : Gal(K/F)) (b : B) :
    S.translate (σ * δ) b = S.translate σ (S.translate δ b) := by
  apply MonoidHom.ext
  intro y
  change b (ofAdd (torusAction F K S.torus (σ * δ)⁻¹ y.toAdd)) = _
  rw [mul_inv_rev, map_mul]
  rfl

private theorem translate_one (b : B) : S.translate 1 b = b := by
  apply MonoidHom.ext
  intro y
  change b (ofAdd (torusAction F K S.torus (1 : Gal(K/F))⁻¹ y.toAdd)) = _
  rw [inv_one, map_one]
  rfl

/-- Contragredient action on the orbit torus dual, pulled back to the Weil group. -/
def weilAction : torusActions W B where
  toFun w :=
    { toFun := S.translate (p w)
      invFun := S.translate (p w)⁻¹
      left_inv b := by rw [← S.translate_mul, inv_mul_cancel, S.translate_one]
      right_inv b := by rw [← S.translate_mul, mul_inv_cancel, S.translate_one]
      map_mul' _ _ := rfl }
  map_one' := MulEquiv.ext fun b => by
    change S.translate (p 1) b = b
    rw [map_one, translate_one]
  map_mul' w w' := MulEquiv.ext fun b => by
    change S.translate (p (w * w')) b = _
    rw [map_mul, S.translate_mul]
    rfl

variable [IsSepClosure F K] [FiniteDimensional F L]

omit [FiniteDimensional F L] in
theorem weilAction_axis (w : W) (b : B) (i : I) :
    (S.weilAction p w b) (ofAdd (S.axis i)) = b (ofAdd (S.axis ((p w).symm.toAlgHom.comp i))) := by
  change b (ofAdd (torusAction F K S.torus (p w)⁻¹ (S.axis i))) = _
  rw [S.axis_action]
  rfl

include hτ g in
theorem fixed_of_dense (hp : DenseRange p) (b : B) (hb : ∀ w, S.weilAction p w b = b) :
    b ∈ fixedDual (torusAction F K S.torus) := by
  intro σ y
  suffices e : S.translate σ⁻¹ b = b by
    have h := DFunLike.congr_fun e (ofAdd y)
    change b (ofAdd (torusAction F K S.torus σ⁻¹⁻¹ y)) = _ at h
    rwa [inv_inv] at h
  apply S.dual_ext hτ g
  intro i
  have : FiniteDimensional F i.fieldRange := i.equivFieldRange.toLinearEquiv.finiteDimensional
  have ho := i.fieldRange.fixingSubgroup_isOpen.preimage
    (show Continuous (fun δ : Gal(K/F) => σ⁻¹ * δ⁻¹) from continuous_const.mul continuous_inv)
  obtain ⟨w, hw⟩ := hp.exists_mem_open ho ⟨σ⁻¹, by simp⟩
  have h : (p w).symm.toAlgHom.comp i = σ.toAlgHom.comp i := by
    apply AlgHom.ext
    intro x
    exact σ.symm_apply_eq.mp ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hw (i x) ⟨x, rfl⟩)
  change b (ofAdd (torusAction F K S.torus σ⁻¹⁻¹ (S.axis i))) = _
  rw [inv_inv, S.axis_action, ← h, ← S.weilAction_axis, hb]

end OrbitTorus

/-- Dual coroot values before restriction. Opposite evaluations are reciprocal,
Weil transport permutes them, and the differential is in their common kernel. -/
structure DualCoroot (τ : Gal(L/F)) (p : W →* Gal(K/F)) (D : TorusComplex W U' V') where
  eval : I → V' →* ℂˣ
  neg : ∀ i v, eval (i.comp τ.toAlgHom) v = (eval i v)⁻¹
  equivariant : ∀ w i v, eval i (D.act₁ w v) = eval ((p w).symm.toAlgHom.comp i) v
  killed : ∀ i u, eval i (D.d u) = 1

namespace DualCoroot
variable [IsSepClosure F K] [FiniteDimensional F L] {p : W →* Gal(K/F)} (d : DualCoroot τ p D)

/-- Restriction to the dual orbit torus from the dual complex. -/
def restrict (hτ : Function.Involutive τ) (g : Gauge τ K) : V' →* B where
  toFun v := S.dual hτ g (fun i => d.eval i v)
  map_one' := by
    apply S.dual_ext hτ g
    intro i
    rw [S.dual_axis hτ g _ (fun i => d.neg i 1), map_one]
    rfl
  map_mul' x y := by
    apply S.dual_ext hτ g
    intro i
    rw [MonoidHom.mul_apply, S.dual_axis hτ g _ (fun i => d.neg i _),
      S.dual_axis hτ g _ (fun i => d.neg i _), S.dual_axis hτ g _ (fun i => d.neg i _), map_mul]

theorem restrict_axis (i : I) (v : V') :
    d.restrict S hτ g v (ofAdd (S.axis i)) = d.eval i v :=
  S.dual_axis hτ g _ (fun j => d.neg j v) i

theorem restrict_equivariant (w : W) (v : V') :
    d.restrict S hτ g (D.act₁ w v) = S.weilAction p w (d.restrict S hτ g v) := by
  apply S.dual_ext hτ g
  intro i
  rw [restrict_axis, S.weilAction_axis, restrict_axis, d.equivariant]

theorem restrict_killed (u : U') : d.restrict S hτ g (D.d u) = 1 := by
  apply S.dual_ext hτ g
  intro i
  rw [restrict_axis, d.killed]
  rfl

/-- Projection from the dual complex onto the complex of dual points. -/
def projection [TopologicalSpace W] (hτ : Function.Involutive τ) (g : Gauge τ K) :=
  TorusComplex.projection (B' := geometricDual F K S.torus) D (S.weilAction p)
    (d.restrict S hτ g) (d.restrict_equivariant hτ g S) (d.restrict_killed hτ g S)

variable [TopologicalSpace W] {z : (W → U') × V'}

/-- Projecting a dual cycle gives a Galois-fixed point of the dual orbit torus. -/
def fixedPoint (hτ : Function.Involutive τ) (g : Gauge τ K) (hp : DenseRange p) (hz : D.IsCycle z) :
    fixedDual (torusAction F K S.torus) :=
  ClassPairing.dualPoint (a := S.weilAction p) (S := fixedDual (torusAction F K S.torus))
    (S.fixed_of_dense hτ g p hp) ((d.projection S hτ g).cycle hz)

theorem fixedPoint_axis (hp : DenseRange p) (hz : D.IsCycle z) (i : I) :
    (d.fixedPoint S hτ g hp hz).val (ofAdd (S.axis i)) = d.eval i z.2 :=
  d.restrict_axis hτ g S i z.2

end DualCoroot
end Langlands.Endoscopy.Weighted.RootOrbitUnits
