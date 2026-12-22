import Langlands.Endoscopy.Weighted.CommutingUniform
import Langlands.GroupScheme.Lie.WeightSpaceBracket

/-! # Uniform comparison in finite Lie coordinates -/

noncomputable section
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Langlands.GroupScheme.Lie.FieldLie
open ValuativeRel

namespace Langlands.Endoscopy.Weighted.CommutingPerturbation

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 10000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {d n : ℕ}
  (c : FiniteCoordinates G d)

local notation "e" => c.equiv (CommAlgCat.of (CommRingCat.of F) K)

/-- The unit polydisc for a natural system of Lie coordinates. -/
def IntegralCoordinates (y : Additive (lieKernel G K)) : Prop :=
  ∀ i, e y i ≤ᵥ 1

/-- The open polydisc around zero of radius given by the value of `a`. -/
def SmallCoordinates (a : K) (y : Additive (lieKernel G K)) : Prop :=
  ∀ i, e y i <ᵥ a

variable {c} {y z : Additive (lieKernel G K)}

theorem IntegralCoordinates.add (hy : IntegralCoordinates c y) (hz : IntegralCoordinates c z) :
    IntegralCoordinates c (y + z) := by
  intro i
  rw [(e).map_add, Pi.add_apply]
  exact vle_add (hy i) (hz i)

theorem IntegralCoordinates.sub (hy : IntegralCoordinates c y) (hz : IntegralCoordinates c z) :
    IntegralCoordinates c (y - z) := by
  intro i
  have he : e (y - z) = e y - e z := map_sub (e) y z
  rw [he, Pi.sub_apply, (valuation K).vle_one_iff]
  exact (valuation K).map_sub_le ((valuation K).vle_one_iff.mp (hy i))
    ((valuation K).vle_one_iff.mp (hz i))

theorem SmallCoordinates.smul {a t : K} (hy : SmallCoordinates c a y) (ht : t ≤ᵥ 1) :
    SmallCoordinates c a (t • y) := by
  intro i
  rw [(e).map_smul, Pi.smul_apply, smul_eq_mul]
  have hh := mul_vle_mul_left ht (e y i)
  rw [one_mul] at hh
  exact hh.trans_vlt (hy i)

theorem normalize_coordinates (h : ¬ IntegralCoordinates c y) :
    ∃ t : K, t ≤ᵥ 1 ∧ IntegralCoordinates c (t • y) ∧ ∃ i, e (t • y) i = 1 := by
  obtain ⟨j,hj⟩ := not_forall.mp h
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => valuation K (e y k))
    ⟨j, Finset.mem_univ j⟩
  have hm (k : Fin d) : e y k ≤ᵥ e y i :=
    (valuation K).vle_iff_le.mpr (hi k (Finset.mem_univ k))
  have hh := (not_vle.mp hj).trans_vle (hm j)
  have hn := hh.ne_zero
  refine ⟨(e y i)⁻¹, (inv_vle_one hn).mpr hh.vle, ?_, i, ?_⟩
  · intro k
    rw [(e).map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    exact (div_vle_one_iff hn).mpr (hm k)
  · rw [(e).map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hn]

variable [LocallyOfFiniteType G.X.hom] {ρ : MatrixRepresentation G (Fin n)}
  {x : Additive (lieKernel G F)} {a : K}

local notation "XK" => lieKernelMapLinear G (Algebra.ofId F K) x

/-- An integral conjugate of `x + v` forces an integral conjugate of
any small vector commuting with `x + v`, using the same conjugator. -/
theorem ExcludesPair.integral (h : ExcludesPair c ρ x a) (g : AffinePoints G K)
    {v w : Additive (lieKernel G K)} (hv : SmallCoordinates c a v) (hw : SmallCoordinates c a w)
    (hc : ⁅XK + v,w⁆ = 0) (hy : IntegralCoordinates c (adjoint G K g (XK + v))) :
    IntegralCoordinates c (adjoint G K g w) := by
  by_contra hn
  obtain ⟨t, ht, hz, hi⟩ := normalize_coordinates hn
  refine h _ _ v (t • w) hy hz hv (hw.smul ht) hi ?_
    (Ngo.RegularSemisimple.charpoly_conj (adjointRepresentation c) g (XK + v)) ?_
  · rw [lie_smul, ← adjoint_lie, hc, map_zero, smul_zero]
  · rw [← map_smul (adjoint G K g)]
    exact Ngo.RegularSemisimple.charpoly_conj ρ g (t • w)

theorem ExcludesPair.integral_iff (h : ExcludesPair c ρ x a) (ha : 0 <ᵥ a)
    (g : AffinePoints G K) (w : Additive (lieKernel G K))
    (hw : SmallCoordinates c a w) (hc : ⁅XK,w⁆ = 0) :
    IntegralCoordinates c (adjoint G K g XK) ↔
      IntegralCoordinates c (adjoint G K g (XK + w)) := by
  constructor
  · intro hy
    have h0 : SmallCoordinates c a (0 : Additive (lieKernel G K)) := by
      intro i
      rw [(e).map_zero]
      exact ha
    have hz := h.integral g h0 hw (by rw [add_zero, hc]) (by rwa [add_zero])
    rw [map_add]
    exact hy.add hz
  · intro hy
    have hz := h.integral g hw hw (by rw [add_lie, hc, lie_self, add_zero]) hy
    have hsub := hy.sub hz
    rwa [map_add, add_sub_cancel_right] at hsub

/-- A single radius suffices for all conjugators in all valued extensions. -/
theorem uniform_integralCoordinates [ValuativeRel F] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    (c : FiniteCoordinates G d) (hx : ToralCentralizer G x.toMul) :
    ∃ a : F, a ≠ 0 ∧ a ≤ᵥ 1 ∧
      ∀ (L : Type u) [Field L] [Algebra F L] [ValuativeRel L] [ValuativeExtension F L]
        (w : Additive (lieKernel G L)), SmallCoordinates c (algebraMap F L a) w →
        ⁅lieKernelMapLinear G (Algebra.ofId F L) x,w⁆ = 0 → ∀ g : AffinePoints G L,
        (IntegralCoordinates c (adjoint G L g (lieKernelMapLinear G (Algebra.ofId F L) x)) ↔
          IntegralCoordinates c (adjoint G L g (lieKernelMapLinear G (Algebra.ofId F L) x + w))) := by
  obtain ⟨N, σ, hσ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  have : IsClosedImmersion σ.hom.hom.left := hσ
  have hi : Function.Injective (σ.kernelDifferential (AlgebraicClosure F)) :=
    kernelDifferential_injective σ (Over.mono_of_mono_left _)
  obtain ⟨r, hr, hr', h⟩ := uniform_excludesPair c σ x hx hi
  refine ⟨r, hr, hr', ?_⟩
  intro L _ _ _ _ w hw hc g
  exact (h L).integral_iff (zero_vlt_iff.mpr ((map_ne_zero _).mpr hr)) g w hw hc

end Langlands.Endoscopy.Weighted.CommutingPerturbation
