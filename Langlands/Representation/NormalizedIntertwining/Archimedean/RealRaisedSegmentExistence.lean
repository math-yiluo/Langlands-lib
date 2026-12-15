import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCharacterSegmentLine
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentQuotient

/-! # Raising a real rank-two segment by an arbitrary nonnegative integer -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.HarmonicAnalysis Langlands.LocalFactor.Archimedean
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
namespace SingleTranslation

private theorem discreteBlock (d : ComplexCharacterData) (hd : 0 < d.weight) :
    ∃ δ : Block ℝ 2, δ.IsIrreducibleAdmissible ∧ IsRealLanglandsParameter δ [.induced d] := by
  let ds := [RealBlock.induced d]
  have hr : realRank ds = 2 := RealCartanBlockLayout.realRank_singleton _
  have hirr := realTemperedStandardIrreducible 2 ds hr (by simp [ds])
  obtain ⟨δ,T,hT,hbij,hδ⟩ := exists_realBlock_of_irreducible (show 0 < 2 by decide)
    (isRealGKModule_realStandardModule 2 ds) hirr (realStandardAdmissible 2 ds)
  have : Nontrivial δ.KFinite := hδ.1.1
  obtain ⟨hK,hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hT
  refine ⟨δ,hδ,hr,by simp [IsRealLanglandsOrdered],?_,T,LinearMap.ne_zero_of_surjective hbij.2,
    fun u f => ?_, fun X f => ?_⟩
  · simpa using hd
  · obtain ⟨hf,heq⟩ := (isRealStandardIntertwiner_id 2 ds).1 u f
    exact ⟨hf,(congrArg T heq).trans (hK ⟨_,u.2⟩ f)⟩
  · obtain ⟨hf,heq⟩ := (isRealStandardIntertwiner_id 2 ds).2 X f
    exact ⟨hf,(congrArg T heq).trans (hL (1 ⊗ₜ X) f)⟩

private theorem segment (δ : Block ℝ 2) (hδ : δ.IsIrreducibleAdmissible)
    (h : ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t) (k n : ℕ) (hn : (k+1)*2 = n) :
    ∃ X : Block ℝ n, IsSegmentQuotient X δ k (by decide) hn (-(k : ℝ)/2) := by
  subst n
  exact realSegmentQuotientExistence 2 (by decide) δ hδ h k _

/-- Raising the weight by twice the discrete parameter increment preserves the exponent. -/
def raisedData (d : ComplexCharacterData) (m : ℕ) : ComplexCharacterData :=
  characterOfParams (d.weight + 2 * m) d.exponent

variable (k m : ℕ) (d : ComplexCharacterData)

/-- A centered segment quotient with the raised parameter and its exact two line entries. -/
def RealRaisedSegmentExistence : Prop :=
  IsRealUnitaryDiscreteBlock (.induced d) →
  IsRealUnitaryDiscreteBlock (.induced (raisedData d m)) ∧
  segmentDiagonal k 0 (raisedData d m) = segmentDiagonal k m d ∧
  ∃ (δ : Block ℝ 2) (X : Block ℝ ((k+1)+(k+1))),
    δ.IsIrreducibleAdmissible ∧ IsRealLanglandsParameter δ [.induced (raisedData d m)] ∧
    IsDiscreteSeriesBlock realParameterSystem δ (realDiscreteParameter (.induced d) + m) ∧
    IsSegmentQuotient X δ k (by decide) (Nat.mul_two _) (-(k : ℝ)/2)

theorem realRaisedSegmentExistence : RealRaisedSegmentExistence k m d := by
  intro hd
  have hpos : 0 < (raisedData d m).weight := by
    change 0 < d.weight + 2 * (m : ℤ)
    have h : 0 < d.weight := hd.2
    omega
  have hu : IsRealUnitaryDiscreteBlock (.induced (raisedData d m)) := ⟨hd.1,hpos⟩
  refine ⟨hu,?_,?_⟩
  · funext i
    fin_cases i <;> simp [segmentDiagonal, raisedData] <;> ring
  · obtain ⟨δ,hδ,hp⟩ := discreteBlock _ hpos
    have hs : IsDiscreteSeriesBlock realParameterSystem δ (realDiscreteParameter (.induced d) + m) := by
      refine ⟨RealBlock.induced (raisedData d m),hp,hu,?_⟩
      change ((d.weight + 2 * (m : ℤ) : ℤ) : ℝ)/2 = (d.weight : ℝ)/2 + m
      push_cast
      ring
    obtain ⟨X,hX⟩ := segment δ hδ ⟨_,hs⟩ k _ (Nat.mul_two _)
    exact ⟨δ,X,hδ,hp,hs,hX⟩

#check RealRaisedSegmentExistence
end SingleTranslation
end Langlands.NormalizedIntertwining.Archimedean
