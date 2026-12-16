import Langlands.Representation.RealReductive.CayleyWallRootParity

/-! # Testing for a single singular pair on the initial Levi Cartan -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical
namespace Langlands.RealReductive
open private exp_root_eq_one_of_mem_center from
  Langlands.Representation.RealReductive.CompactCartanWeylCharacterCentreProof
namespace RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance
open private root_ne_double_of_isRoot from Langlands.Representation.RealReductive.CompactCartanRhoPairing
open private exp_half_period_sq from Langlands.Representation.RealReductive.CayleyWallRootParity
universe u v w
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {R : RealReductiveGroup A G} {h t : LieSubalgebra ℝ R.lieAlgebra}

section Compact
variable {lam β : t →ₗ[ℝ] ℂ}
local notation "N" => R.compactCartanCorootGenerator β
local notation "c" => R.compactCartanCorootEvaluation β

private theorem eq_of_nonneg_even_singular (hI : R.IsInnerType) (ht : R.IsCompactCartan t)
    (hb : R.IsRoot t β) (hz : R.rootPairing t lam β = 0)
    (ho : ∀ γ : t →ₗ[ℝ] ℂ, R.IsRoot t γ → γ N = 0 → R.rootPairing t lam γ ≠ 0)
    (n : ℕ) (γ : t →ₗ[ℝ] ℂ) (hr : R.IsRoot t γ) (hs : R.rootPairing t lam γ = 0)
    (he : c γ = 2 * (n : ℝ)) : γ = β := by
  induction n generalizing γ with
  | zero =>
    have he' : γ N = 0 := by
      apply Complex.ext
      · exact (compactCartanRootNegation R t ht γ hr).1 _
      · rw [← R.compactCartanCorootEvaluation_eq_im_generator, he]; simp
    exact (ho γ hr he' hs).elim
  | succ n ih =>
    by_cases heq : γ = β
    · exact heq
    have hpos : 0 < R.rootPairing t γ β := by
      have hpos : 0 < c γ := by rw [he]; positivity
      rw [R.compactCartanCorootEvaluation_apply] at hpos
      exact pos_of_mul_pos_right hpos (div_nonneg (by norm_num) (rootPairing_self_pos R ht hb).le)
    have hsub := R.isCartanRoot_sub_of_rootPairing_pos_of_isEllipticCartan hI ht.isEllipticCartan
      hb hr heq hpos
    have hsing : R.rootPairing t lam (γ - β) = 0 := by
      rw [sub_eq_add_neg, R.rootPairing_add ht.2, R.rootPairing_neg ht.2, hs, hz, neg_zero, add_zero]
    have he' : c (γ - β) = 2 * (n : ℝ) := by
      rw [map_sub, he, R.compactCartanCorootEvaluation_self ht hb, Nat.cast_succ]; ring
    have heq' := ih _ hsub hsing he'
    exact (root_ne_double_of_isRoot R ht hb hr (by rw [two_smul]; exact sub_eq_iff_eq_add.mp heq')).elim

/-- If no singular root is orthogonal to the distinguished singular root,
all further singular roots have negative sign at its half-period. -/
theorem singular_eq_or_exp_half_period_neg (hI : R.IsInnerType) (ht : R.IsCompactCartan t)
    (hb : R.IsRoot t β) (hz : R.rootPairing t lam β = 0)
    (ho : ∀ γ : t →ₗ[ℝ] ℂ, R.IsRoot t γ → γ N = 0 → R.rootPairing t lam γ ≠ 0)
    {γ : t →ₗ[ℝ] ℂ} (hr : R.IsRoot t γ) (hs : R.rootPairing t lam γ = 0) :
    (γ = β ∨ γ = -β) ∨ Complex.exp (γ (Real.pi • N)) = -1 := by
  rcases sq_eq_one_iff.mp (exp_half_period_sq hI ht hb hr) with h | h
  · left
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
    have he : c γ = 2 * (n : ℝ) := by
      rw [R.compactCartanCorootEvaluation_eq_im_generator]
      have hi := congrArg Complex.im hn
      simp [Complex.real_smul] at hi
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    cases n with
    | ofNat n =>
      exact Or.inl (eq_of_nonneg_even_singular hI ht hb hz ho n γ hr hs (by simpa using he))
    | negSucc n =>
      have he' : c (-γ) = 2 * ((n+1 : ℕ) : ℝ) := by
        rw [map_neg, he, Int.cast_negSucc, Nat.cast_succ]; ring
      have hz' : R.rootPairing t lam (-γ) = 0 := by rw [R.rootPairing_neg ht.2, hs, neg_zero]
      exact Or.inr (neg_eq_iff_eq_neg.mp (eq_of_nonneg_even_singular hI ht hb hz ho (n+1) (-γ)
        (compactCartanRootNegation R t ht γ hr).2 hz' he'))
  · exact Or.inr h
end Compact

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "k" => C.inverseCayleyCartan (And.left hh)
local notation "b" => C.inverseCayleyRoot (And.left hh)
local notation "N" => C.inverseCayleyNormal (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "J" => C.wallParameterLift hh hα ht Q hQ
local notation "L" => C.wallLeviForm hh Q hQ
local notation "ι" => Q.zeroLeviCartanInclusion zeroLeviLieAlgebra hh hQ
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
local notation "c" => C.wallLeviSign hh ht Q hQ

/-- Test the Levi parameter against restrictions of initial Cartan roots
with sign minus one on the coroot element. -/
def IsRegularOnNegativeCorootRoots (p : B →ₗ[ℝ] ℂ) : Prop :=
  ∀ γ ∈ C.negativeCorootRoots, Q.zeroLevi.rootPairing B p (γ.comp ι) ≠ 0

theorem rootPairing_wallParameterLift_eq (p : B →ₗ[ℝ] ℂ) (γ : k →ₗ[ℝ] ℂ) :
    R.rootPairing k (J p) γ = Q.zeroLevi.rootPairing B p (L γ) := by
  rw [Q.zeroLevi.rootPairing_comm (hB).2, R.rootPairing_comm ht.2]
  have he := C.rootPairing_wallLeviForm hh hα ht Q hQ γ (C.wallParameterLift_normal hh hα ht Q hQ p)
  rw [C.wallLeviForm_wallParameterLift] at he
  exact he.symm

set_option maxHeartbeats 1100000 in
/-- For regular Levi parameters, a single singular pair on the compact lift
is equivalent to regularity on the indicated initial Cartan roots. -/
theorem isSingularOnlyAt_wallParameterLift_iff (hI : R.IsInnerType) {p : B →ₗ[ℝ] ℂ}
    (hp : Q.zeroLevi.IsRegularParameter B p) :
    R.IsSingularOnlyAt (J p) b ↔ C.IsRegularOnNegativeCorootRoots hh Q hQ p := by
  have hg := C.corootGenerator_inverseCayleyRoot hh ht
  have hb : R.IsRoot k b := (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  have hone : Complex.exp (b (Real.pi • N)) = 1 := by
    rw [← hg, map_smul, compactCartanCorootGenerator_value ht hb, Complex.real_smul]
    exact Complex.exp_eq_one_iff.mpr ⟨1, by push_cast; ring⟩
  constructor
  · intro hs γ hγ hz
    let δ := C.inverseCayleyForm hh.1 γ
    have hr : R.IsRoot k δ := C.isRoot_inverseCayleyForm hh hγ.1
    have he : C.splitWallParameter hh δ = γ := C.splitWallParameter_inverseCayleyForm hh γ
    have hneg := (C.mem_negativeCorootRoots_splitWallParameter hh hr).mp (he.symm ▸ hγ)
    have hv : R.rootPairing k (J p) δ = 0 := by
      rw [C.rootPairing_wallParameterLift_eq, show L δ = γ.comp ι by rw [← he]; rfl]
      exact hz
    rcases hs δ hr hv with h | h
    · rw [h,hone] at hneg; norm_num at hneg
    · rw [h,LinearMap.neg_apply,Complex.exp_neg,hone] at hneg; norm_num at hneg
  · intro hreg γ hr hz
    have ho : ∀ δ : k →ₗ[ℝ] ℂ, R.IsRoot k δ → δ (R.compactCartanCorootGenerator b) = 0 →
        R.rootPairing k (J p) δ ≠ 0 := by
      rw [hg]
      apply (C.isRegularParameter_wallLeviForm_iff hh hα ht Q hQ).mp
      rwa [C.wallLeviForm_wallParameterLift]
    apply (singular_eq_or_exp_half_period_neg hI ht hb (C.rootPairing_wallParameterLift hh hα ht Q hQ p)
      ho hr hz).resolve_right
    intro hneg
    rw [hg] at hneg
    rw [C.rootPairing_wallParameterLift_eq] at hz
    exact hreg _ ((C.mem_negativeCorootRoots_splitWallParameter hh hr).mpr hneg) hz

include ht in
theorem negativeCorootRoots_eq_empty_of_central (hc : C.corootSign ∈ Subgroup.center G) :
    C.negativeCorootRoots = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro γ hγ
  have hr := C.isRoot_inverseCayleyForm hh hγ.1
  have he := C.splitWallParameter_inverseCayleyForm hh γ
  have hneg := (C.mem_negativeCorootRoots_splitWallParameter hh hr).mp (he.symm ▸ hγ)
  rw [C.corootSign_eq_exp] at hc
  rw [exp_root_eq_one_of_mem_center ht hr (Real.pi • N) hc] at hneg
  norm_num at hneg

variable [ConnectedSpace G] {δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup}

include hα in
/-- A criterion on the initial Cartan, using the parameter of a connected
constituent of the inducing series. -/
theorem hasOnePairWallSeries_of_regularOnNegativeCorootRoots
    [MeasurableSpace G] [BorelSpace G] {μ : Measure Q.zeroLevi.zeroGroup} [μ.IsHaarMeasure]
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) {p : B →ₗ[ℝ] ℂ}
    (hl : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B p)
    (hp : C.IsRegularOnNegativeCorootRoots hh Q hQ p)
    (hs : ∃ x : δ.Space, x ≠ 0 ∧ δ.action c x = C.corootParitySign • x) :
    Q.HasOnePairWallSeries δ := by
  have hr := Q.zeroLevi.isRegularParameter_of_connectedDiscreteSeriesParameter
    Q.zeroLevi_zeroGroup_eq_top μ hB hl
  exact C.hasOnePairWallSeries_of_corootParity hh ht hα Q hQ hd hl
    ((C.isSingularOnlyAt_wallParameterLift_iff hh hα ht Q hQ R.isInnerType_of_connectedSpace hr).mpr hp) hs

include hα in
set_option maxHeartbeats 1300000 in
/-- For a central coroot element the only scalar to test is minus one,
and every inducing discrete series has the required parameter regularity. -/
theorem hasOnePairWallSeries_of_central_corootSign
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) (hc : C.corootSign ∈ Subgroup.center G)
    (hs : ∃ x : δ.Space, x ≠ 0 ∧ δ.action c x = -x) : Q.HasOnePairWallSeries δ := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace Q.zeroLevi.zeroGroup := Q.zeroLevi.locallyCompactSpace_zeroGroup
  let μ : Measure Q.zeroLevi.zeroGroup := Measure.haar
  let : μ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure Q.zeroLevi.zeroGroup).IsHaarMeasure
  obtain ⟨p,hl⟩ := Q.zeroLevi.exists_connectedDiscreteSeriesParameter
    Q.zeroLevi_zeroGroup_eq_top μ hB hd
  have he := C.negativeCorootRoots_eq_empty_of_central hh ht hc
  apply C.hasOnePairWallSeries_of_regularOnNegativeCorootRoots hh hα ht Q hQ hd hl
  · simp [IsRegularOnNegativeCorootRoots, he]
  · simpa [corootParitySign, he] using hs

include hα in
/-- The transformed decomposition for zero exponent when the coroot element
is central in the ambient group and acts by minus one on some nonzero vector. -/
theorem hasCayleyDecomposition_of_central_corootSign
    (hR : R.IsConnectedRealPoints) (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (hc : C.corootSign ∈ Subgroup.center G)
    (hs : ∃ x : δ.Space, x ≠ 0 ∧ δ.action c x = -x) : Q.HasCayleyDecomposition δ 0 := by
  have hbasic : Q.IsBasicData δ 0 := ⟨Q.isCuspidal_of_hasCompactCartan ⟨_,hB⟩,Or.inl hd⟩
  exact Q.hasCayleyDecomposition_of_wallSeries δ hR hd hbasic.isUnitary
    (C.hasOnePairWallSeries_of_central_corootSign hh hα ht Q hQ hd hc hs)
end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
