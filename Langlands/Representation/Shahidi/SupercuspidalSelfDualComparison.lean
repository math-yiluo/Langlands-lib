import Langlands.Representation.Shahidi.LeviRankOneComparison
import Langlands.Representation.Shahidi.EqualRankDetectsNormalization
import Langlands.Representation.Shahidi.ComparisonScalarPadding
import Langlands.Representation.Shahidi.EqualRankSupercuspidalUniform
import Langlands.Representation.LevelZero.Existence
import Langlands.Representation.RankinSelberg.SupercuspidalLFactorCharacterizationSupport
import Langlands.Representation.RankinSelberg.HighlyRamified.UniverseTransport
import Langlands.Representation.RankinSelberg.UnequalRankDualCharacterChange

/-! # Self-dual normalization for the supercuspidal comparison -/

noncomputable section
open scoped NNReal
set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open LocalFactor LocalFactor.PadicAbelian RankinSelberg.DominantRankTransport

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d

variable (m : ℕ) (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : SelfDualHaar F.canonicalTopologicalData ψ)

set_option hygiene false in
local notation "Rep[" i "]" => SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (i + 1) F.Carrier)

private theorem exists_generic_supercuspidal :
    ∃ S : Rep[m], IsGeneric ψ m S.representation ∧ GeneralLinear.IsSupercuspidal S.representation := by
  obtain ⟨A, hirr, hadm, hvan⟩ := LevelZero.exists_irreducible_supercuspidal_smoothRep F.Carrier m
  have hsc : GeneralLinear.IsSupercuspidal A.representation := ⟨hadm, hvan⟩
  have hA := SupercuspidalLFactorCharacterization.isGeneric_of_isSupercuspidal F ψ m A hirr hsc
  let e := HighlyRamified.uliftRepresentationEquiv.{_,uF,uV} A.representation
  have hg := (isGeneric_iff_of_equiv ψ m e).mp hA
  exact ⟨SmoothRep.of _ hg.2.1.1, hg, GeneralLinear.isSupercuspidal_of_equiv e hsc⟩

set_option maxHeartbeats 1500000 in
/-- Reflection of the equal-rank theorem makes the discrepancy from the
self-dual normalization a single positive scalar on the entire second rank. -/
theorem uniformLeviComparisonScalar_of_supercuspidal (hψ : (T).additiveConductor ψ = 0)
    (A : Rep[m+1]) (hA : IsGeneric ψ (m + 1) A.representation)
    (hsc : GeneralLinear.IsSupercuspidal A.representation) :
    ∃ t : ℝ, 0 < t ∧ UniformLeviComparisonScalar F A ψ ν (m + 1) (t : ℂ) := by
  have hψ' := (HighlyRamified.additiveConductor_scale_neg_one F ψ).trans hψ
  obtain ⟨νI, hI⟩ := leviUniformSupercuspidalEqualRank.{uF,max uF uV} F m
    (ψ.scale (-1)) (negatedSelfDualHaar F ψ ν) hψ'
  let c := Measure.addHaarScalarFactor ν.val.measure νI.measure
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have he : ν.val.measure = c • νI.measure := Measure.isAddLeftInvariant_eq_smul _ _
  let d := m + 1 + 1
  let k := c ^ (d * d)
  have hk : 0 < k := pow_pos hc _
  have hr : rectangularMeasure ν.val d d = k • rectangularMeasure νI d d :=
    rectangularMeasure_eq_smul c he d d
  refine ⟨(k : ℝ)⁻¹, inv_pos.mpr hk, ?_⟩
  intro B hB ωB hωB
  obtain ⟨ωA, hωA⟩ := UniformRankOneTwist.exists_hasGLCentralCharacter F A.representation hA.2.1 hA.1
  obtain ⟨C, G, hC, hG, hCG⟩ := leviLocalCoefficientGammaComparison_of_reflection F
    A.representation B.representation ψ ν ωA ωB hA hB hωA hωB νI ν.val
    (hI _ _ (isGeneric_reflectedBlock F B.representation ψ hB)
      (isGeneric_reflectedBlock F A.representation ψ hA)
      (isSupercuspidal_reflectedBlock F A.representation hsc) _
      (hasGLCentralCharacter_reflectedBlock F A.representation ωA hωA))
  have hs := leviShahidiLocalCoefficient_smul_measure F A.representation B.representation hC
    hk.ne' (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  rw [← hr, one_smul] at hs
  refine ⟨(k : ℂ)⁻¹ • C, G, hs, hG, ?_⟩
  rw [hCG, Complex.ofReal_inv]

/-- With a supercuspidal first block, all generic second blocks of at most
its rank have the comparison for self-dual measures. -/
def SelfDualSupercuspidalAgainstSmaller : Prop :=
  ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V),
    IsGeneric ψ m π → GeneralLinear.IsSupercuspidal π →
    ∀ b ≤ m, ∀ {W : Type uV} [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear (b + 1) F.Carrier) W),
      IsGeneric ψ b ρ → ∀ ω : F.Carrierˣ →* ℂˣ,
      Classification.HasGLCentralCharacter F.Carrier (b + 1) ρ ω →
      IsRectangularLeviGammaComparison F ψ ν ν.val π ρ ω

set_option maxHeartbeats 2000000 in
theorem selfDualSupercuspidalAgainstSmaller (hψ : (T).additiveConductor ψ = 0) :
    SelfDualSupercuspidalAgainstSmaller.{uF,max uF uV} F m ψ ν := by
  induction m generalizing ψ with
  | zero =>
    intro V _ _ π hπ _ b hb
    obtain rfl := Nat.eq_zero_of_le_zero hb
    intro W _ _ ρ hρ ω hω
    exact leviRankOneLocalCoefficientGamma.{uF,max uF uV} F ψ ν hψ π ρ hπ hρ ω hω
  | succ m ih =>
    have ha : SelfDualSupercuspidalComparison.{uF,max uF uV} F (m+1) ψ ν m := by
      have hψ' := (HighlyRamified.additiveConductor_scale_neg_one F ψ).trans hψ
      apply selfDualSupercuspidalComparison_reverse F (m+1) ψ ν m
      apply selfDualSupercuspidalComparison_adjacent F m _ _ hψ'
      cases m with
      | zero => exact exactAdjacentNormalization_zero F _ _
      | succ k =>
        apply exactAdjacentNormalization_of_diagonalComparison F k _ (negatedSelfDualHaar F ψ ν) hψ'
        have hψ'' := (HighlyRamified.additiveConductor_scale_neg_one F (ψ.scale (-1))).trans hψ'
        intro V _ _ π hπ hsc ω hω
        exact ih _ _ hψ'' π hπ hsc _ le_rfl π hπ ω hω
    intro V _ _ π hπ hsc b hb W _ _ ρ hρ ω hω
    let A := SmoothRep.of π hπ.2.1.1
    let B := SmoothRep.of ρ hρ.2.1.1
    obtain ⟨t, ht, hU⟩ := uniformLeviComparisonScalar_of_supercuspidal.{uF,uV} F m ψ ν hψ A hπ hsc
    obtain ⟨S, hS, hscS⟩ := exists_generic_supercuspidal.{uF,uV} F m ψ
    obtain ⟨ωS, hωS⟩ := UniformRankOneTwist.exists_hasGLCentralCharacter F S.representation hS.2.1 hS.1
    have he := ha π S.representation hπ hS hsc hscS ωS hωS
    exact rectangularComparison_of_uniformScalar_predecessor.{uF,uV} F A ψ ν hψ hπ ht hU
      S hS ωS hωS he b hb B hρ ω hω

/-- Supercuspidal pairs in either order with no scalar adjustment. -/
theorem selfDualSupercuspidalComparison (n : ℕ) (hψ : (T).additiveConductor ψ = 0) :
    SelfDualSupercuspidalComparison.{uF,max uF uV} F m ψ ν n := by
  rcases le_total n m with h | h
  · intro V W _ _ _ _ π ρ hπ hρ hsc _ ω hω
    exact selfDualSupercuspidalAgainstSmaller.{uF,uV} F m ψ ν hψ π hπ hsc n h ρ hρ ω hω
  · apply selfDualSupercuspidalComparison_reverse F m ψ ν n
    have hψ' := (HighlyRamified.additiveConductor_scale_neg_one F ψ).trans hψ
    intro V W _ _ _ _ π ρ hπ hρ hsc _ ω hω
    exact selfDualSupercuspidalAgainstSmaller.{uF,uV} F n _ _ hψ' π hπ hsc m h ρ hρ ω hω

end Langlands.Shahidi
