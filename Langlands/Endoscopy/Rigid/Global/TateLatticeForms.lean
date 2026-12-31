import Langlands.Cohomology.Tate.LatticeCupDetection
import Langlands.Stabilization.TwistedElliptic.PairTateTwo

/-! # Degree two and section cochains with coefficients in maps from a lattice -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.TateLattice

open _root_.CategoryTheory groupCohomology Tate
open scoped _root_.CategoryTheory.MonoidalCategory TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private dualRep asMaps asMaps_action integralMap liftAction lift_free from
  Langlands.Cohomology.Tate.LatticeCupDetection

variable {G X : Type u} [Group G] [Fintype G]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DistribMulAction G X]
  (A : Rep.{u} IntegralScalar.{u} G) (c : cocycles₂ A) (hc : IsTateClass A (H2π _ c))

private def down (f : X →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) : X →+ ℤ :=
  integralScalarEquiv.toAddEquiv.toAddMonoidHom.comp f.toAddMonoidHom

omit [Fintype G] in
private theorem pure_eval {R : Type u} [CommRing R] (B V : Rep.{u} R G)
    [Module.Free R V] [Module.Finite R V] (a : B) (f : dualRep V) (x : V) :
    asMaps B V (a ⊗ₜ[R] f) x = f x • a := rfl

include hc in
/-- Each two-cocycle of maps is a multiple of the fundamental cocycle up to a boundary. -/
theorem forms (z : G → G → X →+ A)
    (hz : ∀ g h k x, A.ρ g (z h k (g⁻¹ • x)) + z g (h * k) x =
      z (g * h) k x + z g h x) :
    ∃ (l : X →+ ℤ) (b : G → X →+ A), (∀ (g : G) x, l (g⁻¹ • x) = l x) ∧
      ∀ g h x, z g h x = l x • c (g,h) + (A.ρ g (b h (g⁻¹ • x)) - b (g * h) x + b g x) := by
  let V := Rep.of (liftAction (Representation.ofDistribMulAction ℤ G X))
  let _ : Module.Free IntegralScalar.{u} V := lift_free X
  let _ : Module.Finite IntegralScalar.{u} V := Module.Finite.of_restrictScalars_finite ℤ IntegralScalar.{u} X
  let D := dualRep V
  let _ : Module.Free IntegralScalar.{u} D := inferInstanceAs (Module.Free IntegralScalar.{u} (Module.Dual IntegralScalar.{u} V))
  let t (p : G × G) := (asMaps A V).symm (integralMap (z p.1 p.2))
  have ht (g h : G) (x : V) : asMaps A V (t (g,h)) x = z g h x :=
    LinearMap.congr_fun ((asMaps A V).apply_symm_apply _) x
  have ht' : t ∈ cocycles₂ (A ⊗ D) := by
    apply (mem_cocycles₂_iff _).mpr
    intro g h k
    apply (asMaps A V).injective
    ext x
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, asMaps_action, ht, ht, ht, ht]
    exact (hz g h k x).symm
  obtain ⟨m,b,hb⟩ := Stabilization.TwistedElliptic.TorusClass.tensor_surj A D c hc ⟨t,ht'⟩
  refine ⟨down (X := X) m.val, fun g => -(asMaps A V (b g)).toAddMonoidHom, ?_, ?_⟩
  · intro g x
    exact congrArg ULift.down (LinearMap.congr_fun (m.property g) x)
  intro g h x
  have e := LinearMap.congr_fun (congrArg (asMaps A V) (hb g h)) x
  simp only [map_add, LinearMap.add_apply] at e
  rw [asMaps_action, pure_eval] at e
  change _ = _ + asMaps A V (t (g,h)) x at e
  rw [ht] at e
  change _ + asMaps A V (b (g*h)) x = asMaps A V (b g) x +
    A.ρ g (asMaps A V (b h) (g⁻¹ • x)) + z g h x at e
  rw [show m.val x = ((m.val x).down : IntegralScalar.{u}) from rfl, Int.cast_smul_eq_zsmul] at e
  change z g h x = (m.val x).down • c (g,h) + (A.ρ g (-(asMaps A V (b h) (g⁻¹ • x))) -
    -(asMaps A V (b (g*h)) x) + -(asMaps A V (b g) x))
  rw [map_neg]
  rw [← add_left_cancel_iff (a := asMaps A V (b g) x + A.ρ g (asMaps A V (b h) (g⁻¹ • x))), ← e]
  abel

include hc in
/-- A trivialization of a multiple of the fundamental cocycle comes from a
norm preimage, up to a principal crossed homomorphism. -/
theorem sections (l : X →+ ℤ) (hl : ∀ (g : G) x, l (g⁻¹ • x) = l x)
    (b : G → X →+ A) (hb : ∀ g h x,
      A.ρ g (b h (g⁻¹ • x)) - b (g*h) x + b g x = l x • c (g,h)) :
    ∃ (y : X →+ ℤ) (v : X →+ A), (∀ x, ∑ g : G, y (g⁻¹ • x) = l x) ∧
      ∀ g x, b g x - ∑ t : G, y ((g*t)⁻¹ • x) • c (g,t) = A.ρ g (v (g⁻¹ • x)) - v x := by
  let V := Rep.of (liftAction (Representation.ofDistribMulAction ℤ G X))
  let _ : Module.Free IntegralScalar.{u} V := lift_free X
  let _ : Module.Finite IntegralScalar.{u} V := Module.Finite.of_restrictScalars_finite ℤ IntegralScalar.{u} X
  let D := dualRep V
  let _ : Module.Free IntegralScalar.{u} D := inferInstanceAs (Module.Free IntegralScalar.{u} (Module.Dual IntegralScalar.{u} V))
  let _ : Module.Finite IntegralScalar.{u} D := inferInstanceAs (Module.Finite IntegralScalar.{u} (Module.Dual IntegralScalar.{u} V))
  let m : D.ρ.invariants := ⟨integralMap (integralScalarEquiv.symm.toAddEquiv.toAddMonoidHom.comp l),
    fun g => LinearMap.ext fun x => congrArg ULift.up (hl g x)⟩
  let t (g : G) := (asMaps A V).symm (integralMap (b g))
  have ht (g : G) (x : V) : asMaps A V (t g) x = b g x :=
    LinearMap.congr_fun ((asMaps A V).apply_symm_apply _) x
  have ht' (g h : G) : (A ⊗ D).ρ g (t h) - t (g*h) + t g = c (g,h) ⊗ₜ[IntegralScalar.{u}] m.val := by
    apply (asMaps A V).injective
    ext x
    rw [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, asMaps_action, ht, ht, ht]
    rw [pure_eval, show m.val x = ((l x) : IntegralScalar.{u}) from rfl, Int.cast_smul_eq_zsmul]
    exact hb g h x
  obtain ⟨y,v,hy,hv⟩ := KottwitzFinite.section_surj A D c hc m t ht'
  refine ⟨down (X := X) y, (asMaps A V v).toAddMonoidHom, ?_, ?_⟩
  · intro x
    have he := LinearMap.congr_fun hy x
    rw [Representation.norm, LinearMap.sum_apply] at he
    change (∑ g : G, D.ρ g y : Module.Dual IntegralScalar.{u} V) x = m.val x at he
    rw [LinearMap.sum_apply] at he
    have ee := congrArg integralScalarEquiv.toAddEquiv.toAddMonoidHom he
    rw [map_sum] at ee
    exact ee
  intro g x
  have he := LinearMap.congr_fun (congrArg (asMaps A V) (hv g)) x
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, asMaps_action, ht,
    normZeroCochain, map_sum, LinearMap.sum_apply] at he
  refine (congrArg (b g x - ·) (Finset.sum_congr rfl fun t _ => ?_)).trans he
  rw [pure_eval, show (D.ρ (g*t) y) x = ((down (X := X) y ((g*t)⁻¹ • x)) : IntegralScalar.{u}) from rfl,
    Int.cast_smul_eq_zsmul]

end Langlands.Endoscopy.Rigid.Global.TateLattice
