import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.CartanLengthGeometry
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.LanglandsClassification.MinimalPositiveChamberConjugation
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # The closed Cartan chamber gives a quotient map -/

set_option autoImplicit false

noncomputable section

open Topology

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Multiply two compact factors with a split exponential in the closed chamber
between them. -/
def closedCartanMap (a : R.maximalCompact × P.closedPositiveChamber × R.maximalCompact) : G :=
  (a.1 : G) * (P.splitPartExp a.2.1.val : G) * (a.2.2 : G)

/-- For a minimal pair the closed Cartan map is proper and surjective, hence
is a quotient map for the group topology. -/
def ClosedCartanQuotientStatement : Prop :=
  P.IsMinimal → IsProperMap P.closedCartanMap ∧ IsQuotientMap P.closedCartanMap

set_option maxHeartbeats 600000 in
theorem closedCartanQuotient : P.ClosedCartanQuotientStatement := by
  intro hmin
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := moduleNormedRing_completeSpace 𝔸
  let _ := R.expChartedSpace
  let _ : T2Space G := R.t2Space
  let _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let _ : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have hclosed : IsClosed P.closedPositiveChamber := by
    rw [show P.closedPositiveChamber =
      ⋂ (α : P.positiveRoots), {H : P.splitPart | 0 ≤ α.val H} by
        ext H
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
        rfl]
    exact isClosed_iInter fun α => isClosed_le continuous_const α.val.toContinuousLinearMap.continuous
  let e : P.splitPart →ₗ[ℝ] R.pSpace :=
    P.splitLieMap.codRestrict R.pSpace (fun H => R.mem_pSpace.mpr (P.dagger_eq H H.property))
  let i := e.toContinuousLinearMap
  have hi : Function.Injective i := fun _ _ he =>
    Subtype.ext (congrArg (fun X : R.pSpace => ((X : R.lieAlgebra) : 𝔸)) he)
  have hExp (H : P.splitPart) : (P.splitPartExp H : G) = R.exp (i H : R.lieAlgebra) :=
    P.coe_splitPartExp H
  have hcont : Continuous P.closedCartanMap := by
    change Continuous (fun a : R.maximalCompact × P.closedPositiveChamber × R.maximalCompact =>
      (a.1 : G) * (P.splitPartExp a.2.1.val : G) * (a.2.2 : G))
    simp_rw [hExp]
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (R.continuous_exp.comp (continuous_subtype_val.comp
        (i.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))))).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hsurj : Function.Surjective P.closedCartanMap := by
    intro g
    obtain ⟨Φ, hΦ⟩ := (cartanDecomposition 𝔸 G R).1
    obtain ⟨⟨k, X⟩, hg⟩ := Φ.surjective g
    rw [hΦ, R.cartanMap_apply] at hg
    obtain ⟨l, H, he, hH⟩ := minimalPositiveChamberConjugation P hmin
      (X : R.lieAlgebra) (R.mem_pSpace.mp X.property)
    have hAd : R.adjoint (l : G) (X : R.lieAlgebra) = (i H : R.lieAlgebra) := by
      apply Subtype.ext
      rw [R.ad_apply] at he
      exact he
    have hsplit : (P.splitPartExp H : G) = (l : G) * R.exp (X : R.lieAlgebra) * (l : G)⁻¹ := by
      rw [hExp, ← hAd, R.exp_adjoint_eq]
    refine ⟨(k * l⁻¹, ⟨H, hH⟩, l), ?_⟩
    rw [← hg]
    simp only [closedCartanMap, Subgroup.coe_mul, Subgroup.coe_inv, hsplit]
    group
  obtain ⟨C, hC, hbound⟩ := R.exists_norm_le_mul_cartanLength_exp i hi
  have hproper : IsProperMap P.closedCartanMap := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun K hK => ?_⟩
    obtain ⟨L, hL⟩ := (hK.image R.continuous_cartanLength_of_traceForm).bddAbove
    let T : Set P.closedPositiveChamber :=
      Subtype.val ⁻¹' Metric.closedBall (0 : P.splitPart) (C * L)
    have hT : IsCompact T :=
      hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
    apply (isCompact_univ.prod (hT.prod isCompact_univ)).of_isClosed_subset
      (hK.isClosed.preimage hcont)
    intro a ha
    refine ⟨Set.mem_univ _, ?_, Set.mem_univ _⟩
    have hlen : R.cartanLength (R.exp (i a.2.1.val : R.lieAlgebra)) ≤ L := by
      rw [← R.cartanLength_mul_exp_mul a.1 a.2.2]
      exact hL ⟨P.closedCartanMap a, ha, by simp only [closedCartanMap, hExp]⟩
    exact mem_closedBall_zero_iff.mpr ((hbound a.2.1.val).trans (mul_le_mul_of_nonneg_left hlen hC.le))
  exact ⟨hproper, hproper.isClosedMap.isQuotientMap hcont hsurj⟩

end Langlands.RealReductive.ParabolicPair
