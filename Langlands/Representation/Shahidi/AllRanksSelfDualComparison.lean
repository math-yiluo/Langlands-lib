import Langlands.Representation.Shahidi.GenericBinaryEmbedding
import Langlands.Representation.Shahidi.SupercuspidalSelfDualComparison
import Langlands.Representation.Shahidi.EmbeddedGammaComparison

/-! # Comparison against arbitrary generic blocks by induction on rank -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true
namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier :=
  localCoefficientGammaTopologicalRing T
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldGLGroup (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
  (T).generalLinearTopologicalGroup d

open LocalFactor.PadicAbelian RankinSelberg.DominantRankTransport

set_option hygiene false in
local notation "Rep[" i "]" => SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (i + 1) F.Carrier)

variable {a : ℕ} (A : Rep[a]) (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : SelfDualHaar F.canonicalTopologicalData ψ)

/-- The self-dual formula for all generic second arguments, with the first fixed. -/
def SelfDualComparisonAgainstAll : Prop :=
  ∀ (n : ℕ) (S : Rep[n]), IsGeneric ψ n S.representation → SelfDualLeviPairComparison F A ψ ν S

set_option maxHeartbeats 1500000 in
/-- Reduction in the second argument to supercuspidal tests. -/
theorem selfDualComparisonAgainstAll_of_supercuspidalTests (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ a A.representation)
    (hsc : ∀ (n : ℕ) (S : Rep[n]), IsGeneric ψ n S.representation →
      GeneralLinear.IsSupercuspidal S.representation → SelfDualLeviPairComparison F A ψ ν S) :
    SelfDualComparisonAgainstAll F A ψ ν := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hS
    by_cases hs : GeneralLinear.IsSupercuspidal S.representation
    · exact hsc n S hS hs
    obtain ⟨b,c,h,B,C,hB,hC,he⟩ := hasGenericBinaryEmbedding.{uF,uV} F S ψ hS hs
    subst n
    exact selfDualLeviPairComparison_of_embedding.{uF,uV} F A B C S ψ ν hψ hA hB hC hS he
      (ih b (by omega) B hB) (ih c (by omega) C hC)

/-- Comparison with an arbitrary second argument and supercuspidal first argument. -/
theorem selfDualComparisonAgainstAll_of_supercuspidalFirst (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ a A.representation) (hsA : GeneralLinear.IsSupercuspidal A.representation) :
    SelfDualComparisonAgainstAll F A ψ ν := by
  apply selfDualComparisonAgainstAll_of_supercuspidalTests.{uF,uV} F A ψ ν hψ hA
  intro n S hS hs ω hω
  exact selfDualSupercuspidalComparison.{uF,uV} F a ψ ν n hψ A.representation S.representation
    hA hS hsA hs ω hω

set_option maxHeartbeats 1500000 in
/-- Reflection supplies the supercuspidal tests for an arbitrary first argument. -/
theorem selfDualComparisonAgainstAll (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ a A.representation) : SelfDualComparisonAgainstAll F A ψ ν := by
  apply selfDualComparisonAgainstAll_of_supercuspidalTests.{uF,uV} F A ψ ν hψ hA
  intro n S hS hs ω hω
  obtain ⟨ωA,hωA⟩ := UniformRankOneTwist.exists_hasGLCentralCharacter F A.representation hA.2.1 hA.1
  apply leviLocalCoefficientGammaComparison_of_reflection F A.representation S.representation ψ ν
    ωA ω hA hS hωA hω ν.val ν.val
  have hψ' := (HighlyRamified.additiveConductor_scale_neg_one F ψ).trans hψ
  have hR₁ := isGeneric_reflectedBlock F S.representation ψ hS
  have hR₂ := isGeneric_reflectedBlock F A.representation ψ hA
  exact selfDualComparisonAgainstAll_of_supercuspidalFirst.{uF,uV} F (SmoothRep.of _ hR₁.2.1.1)
    (ψ.scale (-1)) (negatedSelfDualHaar F ψ ν) hψ' hR₁
    (isSupercuspidal_reflectedBlock F S.representation hs) a (SmoothRep.of _ hR₂.2.1.1) hR₂ _
    (hasGLCentralCharacter_reflectedBlock F A.representation ωA hωA)

end Langlands.Shahidi
