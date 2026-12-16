import Langlands.Representation.RealReductive.VoganLieOpposite

/-! # Descent by a nonempty set of negative complementary weights -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra LieAlgebra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe q u v i
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {j : Q →ₗ⁅ℂ⁆ L} {B : WeightBasis H} {J : Type i} [Fintype J]
  {Y X : H}

/-- Half the sum of positive entries of a real weight evaluation. -/
def halfPositiveSum (d : J → ℝ) : ℝ := (∑ a, max (d a) 0) / 2

theorem GradingChamber.rho (C : GradingChamber B Y X) :
    (B.rho Y X).re = halfPositiveSum (fun a => (B.w a X).re) := by
  rw [WeightBasis.rho,LinearMap.smul_apply,smul_eq_mul,inv_mul_eq_div,
    LinearMap.sum_apply,Complex.div_ofNat_re,Complex.re_sum,Finset.sum_filter,halfPositiveSum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hy
  · exact (max_eq_left (le_of_not_gt fun h => (C.negative a h).not_ge hy.le)).symm
  · exact (max_eq_right (C.nonpos a (le_of_not_gt hy))).symm

namespace SymmetricWeightBasis
variable (S : SymmetricWeightBasis j B J) (C : GradingChamber B Y X)

theorem removal_sum (Y X : H) :
    ((S.removalOrder Y X).reverse.map S.w).sum =
      ∑ a ∈ Finset.univ.filter (fun a => (S.w a X).re < 0), S.w a := by
  classical
  have he : (S.removalOrder Y X).reverse.toFinset =
      Finset.univ.filter (fun a => (S.w a X).re < 0) := by
    ext a
    simp [S.mem_removalOrder]
  rw [← he,List.sum_toFinset S.w (List.nodup_reverse.mpr (S.nodup_removalOrder Y X))]

theorem subset_of_shift {s : List (Module.Dual ℂ H)}
    (hs : s.Sublist ((S.removalOrder Y X).reverse.map S.w)) (hn : s ≠ []) :
    ∃ T : Finset J, T.Nonempty ∧ (∀ a ∈ T, (S.w a X).re < 0) ∧ s.sum = ∑ a ∈ T, S.w a := by
  classical
  obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
  refine ⟨t.toFinset,?_,?_,(List.sum_toFinset S.w ((List.nodup_reverse.mpr (S.nodup_removalOrder Y X)).sublist ht)).symm⟩
  · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil t (show t ≠ [] from fun he => hn (by rw [he]; rfl))
    exact ⟨a,List.mem_toFinset.mpr ha⟩
  · intro a ha
    exact (S.mem_removalOrder Y X a).mp (List.mem_reverse.mp (ht.subset (List.mem_toFinset.mp ha)))

variable {τ : Equiv.Perm J} (hτ : ∀ a, S.w (τ a) = - S.w a)
include hτ in
theorem negative_sum (Y X : H) :
    (((S.removalOrder Y X).reverse.map S.w).sum X).re =
      -∑ a, max (S.w a X).re 0 := by
  rw [S.removal_sum,LinearMap.sum_apply,Complex.re_sum,Finset.sum_filter,
    ← Equiv.sum_comp τ (fun a => if (S.w a X).re < 0 then (S.w a X).re else 0),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hτ,LinearMap.neg_apply,Complex.neg_re,neg_lt_zero]
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (le_of_not_gt h),neg_zero]

include C hτ in
theorem grading_evaluation (μ : Module.Dual ℂ H) :
    ((μ + ((S.removalOrder Y X).reverse.map S.w).sum) X).re +
        halfPositiveSum (fun a => (S.weight a X).re) =
      ((μ + B.rho Y) X).re - halfPositiveSum (fun a => (S.w a X).re) := by
  rw [LinearMap.add_apply,Complex.add_re,S.negative_sum hτ,LinearMap.add_apply,
    Complex.add_re,C.rho,halfPositiveSum,Fintype.sum_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,halfPositiveSum]
  ring

variable [FiniteDimensional ℂ Q] [FiniteDimensional ℂ L]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (F : UnitaryForm (π.comp j))
  {μ : Module.Dual ℂ H} {v : V}

include C hτ in
/-- Violation of the complementary weight bound forces a shifted highest
weight differing by a nonempty sum of strictly negative complementary weights. -/
theorem shifted_subset [HasCentralRadical ℂ L] (hi : Function.Injective j)
    (hb : ∀ t : H, F.bar t ∈ H) (hy : F.bar Y = -Y.val)
    (hl : LocallyFinite (π.comp j)) (hv : IsHighest (π.comp j) Y μ v)
    {K : LieSubalgebra ℂ L} {ν : Module.Dual ℂ K}
    {ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}
    (hK : IsSplitCartan K) (hν : IsHarishChandraParameter K ν ψ) (him : ImaginaryOnDerived ν)
    (hs : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (v : V),
      lift ℂ π z.val v = ψ z • v)
    (hd : j X ∈ derivedSeries ℂ L 1) (hg : ∀ a, (S.weight a X).im = 0)
    (hne : halfPositiveSum (fun a => (S.w a X).re) < ((μ + B.rho Y) X).re) :
    ∃ T : Finset J, T.Nonempty ∧ (∀ a ∈ T, (S.w a X).re < 0) ∧
      ∃ μ' : Module.Dual ℂ H, (∃ v', IsHighest (π.comp j) Y μ' v') ∧
        ∃ w : rootReflectionGroup H, w.val (μ' + B.rho Y) = μ + B.rho Y + ∑ a ∈ T, S.w a := by
  obtain ⟨D⟩ := S.oppositeFlag C
  have h := (S.grading_evaluation C hτ μ).trans_ne (sub_pos.mpr hne).ne'
  obtain ⟨s,hsub,hn,μ',hv',w,hw⟩ := D.shifted_highest F hi S.split C.regular B hb hy hl hv
    hK hν him hs hd (S.realAdBasis X hg) h
  obtain ⟨T,hT,hneg,he⟩ := S.subset_of_shift hsub hn
  exact ⟨T,hT,hneg,μ',hv',w,by rw [hw,he,add_right_comm]⟩

end SymmetricWeightBasis
end Langlands.RealReductive.VoganLieResolution
