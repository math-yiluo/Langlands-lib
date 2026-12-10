import Langlands.Algebra.HarishChandra.SplitCartanVerma
import Langlands.Algebra.LieCasimir

/-! # The Casimir on a highest-weight vector -/

noncomputable section

open LieModule Langlands.Algebra.LieCasimir

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra.SortedWeightBasis

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} {X : H} (S : SortedWeightBasis H X)

/-- The sum of the basis weights with positive real value at the chamber element. -/
def positiveWeightSum (Y : H) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i => 0 < realWeight S.w X i), S.w i Y

include S in
private theorem mem_of_mem_zero_weightSpace {y : L} (hy : y ∈ weightSpace L (0 : H → ℂ)) :
    y ∈ H := by
  change y ∈ H.toSubmodule
  rw [← S.b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  have hw := weight_eq_of_basis_repr_ne_zero S.b S.w S.mem hy (Finsupp.mem_support_iff.mp hi)
  exact (S.zero i ((S.realWeight_eq_zero_iff i).mpr hw)).1

variable (B : LinearMap.BilinForm ℂ L) (hB : B.Nondegenerate)
  (hinv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)

include hinv

private theorem dualBasis_mem_neg_weightSpace (i : Fin S.n) :
    B.dualBasis hB S.b i ∈ weightSpace L (-S.w i) := by
  let d := B.dualBasis hB S.b
  rw [mem_weightSpace]
  intro Y
  apply LinearMap.ker_eq_bot.mp hB.ker_eq_bot
  apply S.b.ext
  intro j
  change B ⁅(Y : L), d i⁆ (S.b j) = B ((-S.w i) Y • d i) (S.b j)
  rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv, S.lie_eq]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Pi.neg_apply, d,
    form_dual_left_eq_repr, Module.Basis.repr_self_apply]
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

variable [FiniteDimensional ℂ L]

/-- If `Yν` represents the highest weight `ν` for the invariant form, the Casimir acts on a
highest-weight vector by `ν(Yν)` plus the sum of positive weights evaluated at `Yν`. -/
theorem lift_casimir_apply_of_highestWeight (hsymm : B.IsSymm) (hab : IsLieAbelian H)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (dπ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)
    (ν : H →ₗ[ℂ] ℂ) (Yν : H) (hdual : ∀ Y : H, B (Yν : L) (Y : L) = ν Y)
    (hkill : ∀ y ∈ positiveRootSubmodule H X, dπ y v = 0)
    (hweight : ∀ Y : H, dπ (Y : L) v = ν Y • v) :
    UniversalEnvelopingAlgebra.lift ℂ dπ (casimir B hB) v =
      (ν Yν + S.positiveWeightSum Yν) • v := by
  let d := B.dualBasis hB S.b
  let c (i : Fin S.n) := S.b.repr (Yν : L) i
  have hd (i : Fin S.n) : d i ∈ weightSpace L (-S.w i) :=
    S.dualBasis_mem_neg_weightSpace B hB hinv i
  have hrepr (i : Fin S.n) (hi : realWeight S.w X i ≠ 0) : c i = 0 :=
    S.repr_eq_zero_of_mem hab Yν.property i
      (fun hw => hi ((S.realWeight_eq_zero_iff i).mpr hw))
  have hterm (i : Fin S.n) :
      dπ (S.b i) (dπ (d i) v) =
        c i • dπ (S.b i) v + (if 0 < realWeight S.w X i then S.w i Yν else 0) • v := by
    by_cases hpos : 0 < realWeight S.w X i
    · have hkill_i : dπ (S.b i) v = 0 := hkill _ <|
        Submodule.mem_iSup_of_mem (S.w i) (Submodule.mem_iSup_of_mem hpos (S.mem i))
      have hbr : ⁅S.b i, d i⁆ ∈ H :=
        S.mem_of_mem_zero_weightSpace (by simpa using bracket_mem_weightSpace_add (S.mem i) (hd i))
      have hcomm : dπ (S.b i) (dπ (d i) v) = dπ ⁅S.b i, d i⁆ v := by
        have he := LinearMap.congr_fun (dπ.map_lie (S.b i) (d i)) v
        simpa only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
          hkill_i, map_zero, sub_zero] using he.symm
      let Z : H := ⟨⁅S.b i, d i⁆, hbr⟩
      rw [hcomm, hrepr i hpos.ne', zero_smul, zero_add, ite_eq_left hpos]
      change dπ (Z : L) v = S.w i Yν • v
      rw [hweight Z, ← hdual Z]
      have hpair : B (Yν : L) (Z : L) = S.w i Yν := by
        change B (Yν : L) ⁅S.b i, d i⁆ = S.w i Yν
        rw [← hinv, S.lie_eq, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hsymm.eq (S.b i) (d i)]
        simp [d, form_dual_left_eq_repr]
      rw [hpair]
    · by_cases hneg : realWeight S.w X i < 0
      · have hpos' : 0 < ((-S.w i) X).re := by
          simpa only [Pi.neg_apply, Complex.neg_re, neg_pos, realWeight] using hneg
        have hkill_d : dπ (d i) v = 0 := hkill _ <|
          Submodule.mem_iSup_of_mem (-S.w i) (Submodule.mem_iSup_of_mem hpos' (hd i))
        simp [hkill_d, hrepr i hneg.ne, hpos]
      · have hzero := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
        have hdH : d i ∈ H := S.mem_of_mem_zero_weightSpace (by simpa [(S.zero i hzero).2] using hd i)
        let Y : H := ⟨d i, hdH⟩
        rw [ite_eq_right hpos, zero_smul, add_zero]
        change dπ (S.b i) (dπ (Y : L) v) = c i • dπ (S.b i) v
        rw [hweight Y, map_smul, ← hdual Y, hsymm.eq (Yν : L) (Y : L)]
        congr 1
        exact form_dual_left_eq_repr B hB S.b i (Yν : L)
  have hcartan : ∑ i, c i • dπ (S.b i) v = ν Yν • v := by
    calc
      _ = dπ (∑ i, c i • S.b i) v := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      _ = _ := by rw [show (∑ i, c i • S.b i) = (Yν : L) from S.b.sum_repr _, hweight]
  rw [casimir_eq_sum B hB S.b]
  simp only [map_sum, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, LinearMap.sum_apply,
    Module.End.mul_apply]
  change (∑ i, dπ (S.b i) (dπ (d i) v)) = _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, hcartan, ← Finset.sum_smul, ← add_smul]
  simp only [positiveWeightSum, Finset.sum_filter]

end Langlands.Algebra.HarishChandra.SortedWeightBasis
