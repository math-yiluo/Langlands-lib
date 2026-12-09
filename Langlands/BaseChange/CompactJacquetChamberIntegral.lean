import Langlands.BaseChange.CompactJacquetWeylIntegrands

/-! # The compact Jacquet integral on one ordered slope chamber -/

noncomputable section

namespace Langlands.BaseChange

open Correspondence GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory QuotientIntegration
  RankinSelberg TraceFormula TwistedVanDijk Unramified _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

universe u uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {k n : ℕ}
  (r : Fin k → ℕ) (hr : ∑ i, (r i + 1) = n + 1)

local notation "B" => succBlockShape r hr
local notation "δ" => LocalFieldData.leviModulus (LocalFieldData.ofInstances F.Carrier) B

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ) (hρ : IsAdmissible ρ)
  (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

local notation "ρJ" => BlockShape.normalizedJacquetOf B δ ρ
local notation "AJ" => kappaNormalizedJacquetEnd B hA

set_option maxHeartbeats 1300000 in
private theorem exists_chamber_torus_integral
    (hJ : IsAdmissible ρJ) (μG : Measure (GeneralLinear (n + 1) F.Carrier)) [μG.IsHaarMeasure]
    (T : CompactJacquetSlopeTorus F.Carrier B)
    (ΘG : GeneralLinear (n + 1) F.Carrier → ℂ) (ΘM : BlockShape.Levi B F.Carrier → ℂ)
    (hΘG : ∀ g, IsRegularSemisimple g → HasTwistedCharacterValue ρ hρ A g (ΘG g))
    (hΘM : ∀ l, (∀ i, IsRegularSemisimple (l i)) → HasTwistedCharacterValue ρJ hJ AJ l (ΘM l))
    (f : SchwartzBruhat (GeneralLinear (n + 1) F.Carrier))
    (hfM : IntegrableOn (fun l => kappaParabolicConstantTerm F.Carrier B κ hκ f l * ΘM l)
      T.leviOrbitRange (orbitalDescentLeviHaar F.Carrier B)) :
    ∃ (νG : Measure (LeftQuotient T.val.val)) (τG : Measure T.val.regularPoints),
      SigmaFinite νG ∧ SigmaFinite τG ∧
      T.val.HasOrdinaryLocalPushforwards μG
        (T.val.weightedOrdinaryOrbitMeasure νG τG T.val.discriminantWeight) ∧
      (∫ t in T.val.compactJacquetSlopePoints B T.le_levi,
        T.val.compactJacquetSlopeOrbitIntegrand B νG T.val.discriminantWeight
          (fun g => f g * ΘG g) t ∂τG) =
        (μG.real (integralGL F.Carrier (n + 1)) : ℂ) *
          ∫ l in T.leviOrbitRange,
            kappaParabolicConstantTerm F.Carrier B κ hκ f l * ΘM l
              ∂orbitalDescentLeviHaar F.Carrier B := by
  classical
  obtain ⟨a, ha', hT⟩ := T.exists_regularLeviChamber_centralizer
  have ha : IsRegularSemisimple (BlockShape.leviEmbedding B F.Carrier a) := ha'.2
  let Ts := blockCentralizerTorus B a ha
  let _ (i : Fin k) : LocallyCompactSpace (Ts i).val := (Ts i).isClosed_val.locallyCompactSpace
  let _ (i : Fin k) : SecondCountableTopology (Ts i).val :=
    IsEmbedding.subtypeVal.secondCountableTopology
  let σ (i : Fin k) : Measure (Ts i).val := Measure.haar
  let _ (i : Fin k) : (σ i).IsHaarMeasure :=
    inferInstanceAs (Measure.haar : Measure (Ts i).val).IsHaarMeasure
  let _ (i : Fin k) : SigmaFinite (σ i) := inferInstance
  obtain ⟨ν, μC, hμC, hμCr, νM, _, hνM, htorus, hquotient, hLevi⟩ :=
    compactJacquetLeviWeylHaar F r hr T a ha hT σ
  let _ : μC.IsHaarMeasure := hμC
  let _ : μC.IsMulRightInvariant := hμCr
  obtain ⟨_, hμTr, νG, hνG, hνGsf, hτGsf, hlocal, hchart⟩ :=
    compactJacquetAmbientWeylHaar F.Carrier (n + 1) B T a ha hT σ μC htorus μG
  let _ : (μC.map (T.leviCentralizerToTorus a ha hT)).IsMulRightInvariant := hμTr
  let τG : Measure T.val.regularPoints :=
    (μC.map (T.leviCentralizerToTorus a ha hT)).comap Subtype.val
  let τ (i : Fin k) : Measure (Ts i).regularPoints := (σ i).comap Subtype.val
  let ψ := T.blockRegularTorusPoint a ha hT
  let C := T.val.compactJacquetSlopePoints B T.le_levi
  let L := blockWeylTorusChamber Ts
  let c : ℂ := μG.real (integralGL F.Carrier (n + 1))
  let fM (l : BlockShape.Levi B F.Carrier) :=
    kappaParabolicConstantTerm F.Carrier B κ hκ f l * ΘM l
  let J := blockWeylLeviOrbitIntegrand Ts T ν fM
  have hLevi' := hLevi fM hfM
  have hmap : (τG.restrict C).map ψ = (Measure.pi τ).restrict L := hchart.map_eq
  have hchange : (∫ t in C, J (ψ t) ∂τG) = ∫ s in L, J s ∂Measure.pi τ := by
    rw [← hmap]
    apply (integral_map hchart.measurable.aemeasurable _).symm
    rw [hmap]
    exact hLevi'.2.1.aestronglyMeasurable
  refine ⟨νG, τG, hνGsf, hτGsf, hlocal, ?_⟩
  calc
    _ = ∫ t in C, c * J (ψ t) ∂τG := by
      apply setIntegral_congr_fun (T.val.isOpen_compactJacquetSlopePoints B T.le_levi).measurableSet
      intro t ht
      exact compactJacquetWeylIntegrands B ρ κ hκ hρ A hA hJ T a ha hT μG μC νG νM ν
        hνG hνM hquotient ΘG ΘM hΘG hΘM f t ht
    _ = c * ∫ l in T.leviOrbitRange, fM l ∂orbitalDescentLeviHaar F.Carrier B := by
      rw [integral_const_mul, hchange, ← hLevi'.2.2.2]

/-- On the regular saturation of a slope chamber, the determinant-twisted character
integral equals the normalized Jacquet character integral of the weighted constant term
on the regular Levi chamber, scaled by the ambient compact volume. -/
def CompactJacquetChamberIntegralStatement : Prop :=
  ∀ (hJ : IsAdmissible ρJ) (μG : Measure (GeneralLinear (n + 1) F.Carrier)) [μG.IsHaarMeasure]
    (ΘG : GeneralLinear (n + 1) F.Carrier → ℂ) (ΘM : BlockShape.Levi B F.Carrier → ℂ),
    (∀ g, IsRegularSemisimple g → HasTwistedCharacterValue ρ hρ A g (ΘG g)) →
    (∀ l, (∀ i, IsRegularSemisimple (l i)) → HasTwistedCharacterValue ρJ hJ AJ l (ΘM l)) →
    ∀ (f : SchwartzBruhat (GeneralLinear (n + 1) F.Carrier)),
      let fG (g : GeneralLinear (n + 1) F.Carrier) := f g * ΘG g
      let fM (l : BlockShape.Levi B F.Carrier) :=
        kappaParabolicConstantTerm F.Carrier B κ hκ f l * ΘM l
      let μM := orbitalDescentLeviHaar F.Carrier B
      IntegrableOn fG (compactJacquetSlopeSaturation B) μG →
      IntegrableOn fM (compactJacquetRegularLeviChamber B) μM →
      (∫ g in compactJacquetSlopeSaturation B, fG g ∂μG) =
        (μG.real (integralGL F.Carrier (n + 1)) : ℂ) *
          ∫ l in compactJacquetRegularLeviChamber B, fM l ∂μM

set_option maxHeartbeats 1300000 in
theorem compactJacquetChamberIntegral :
    CompactJacquetChamberIntegralStatement F r hr ρ κ hκ hρ A hA := by
  classical
  intro hJ μG _ ΘG ΘM hΘG hΘM f fG fM μM hfG hfM
  obtain ⟨S, hS⟩ :
      ∃ S : Set (CompactJacquetSlopeTorus F.Carrier B), CompactJacquetSlopeTorus.IsRepresentativeSet S :=
    CompactJacquetSlopeTorus.exists_representativeSet
  let _ : Countable S := (CompactJacquetSlopeTorus.countable_representativeSet hS).to_subtype
  have htorus (T : S) :=
    exists_chamber_torus_integral F r hr ρ κ hκ hρ A hA hJ μG T.val ΘG ΘM hΘG hΘM f
      (hfM.mono_set T.val.leviOrbitRange_subset_regularLeviChamber)
  choose νG τG hνG hτG hlocal htorus using htorus
  have hG := (compactJacquetSlopeWeylIntegral F.Carrier (n + 1) B μG S hS
    νG τG (fun T => T.val.val.discriminantWeight)
    (fun T => by have := hνG T; infer_instance) (fun T => by have := hτG T; infer_instance)
    (fun T => (T.val.val.isLocallyConstant_discriminantWeight
      T.val.val.weylDiscriminant_ne_zero).continuous.measurable)
    (fun T => Filter.Eventually.of_forall fun t =>
      T.val.val.discriminantWeight_pos t (T.val.val.weylDiscriminant_ne_zero t))
    hlocal fG hfG).2.2.2
  have hsum : μM.restrict (compactJacquetRegularLeviChamber B) =
      Measure.sum (fun T : S => μM.restrict T.val.leviOrbitRange) := by
    rw [← CompactJacquetSlopeTorus.iUnion_leviOrbitRange_eq_regularLeviChamber hS,
      Measure.restrict_iUnion (CompactJacquetSlopeTorus.pairwiseDisjoint_leviOrbitRange hS)
        (fun T => T.val.isOpen_leviOrbitRange.measurableSet)]
  have hfSum : Integrable fM (Measure.sum (fun T : S => μM.restrict T.val.leviOrbitRange)) :=
    hsum ▸ hfM
  rw [hG, hsum, integral_sum_measure hfSum, ← tsum_mul_left]
  exact tsum_congr htorus

end Langlands.BaseChange
