import Langlands.BaseChange.CyclicInductionRestriction
import Langlands.BaseChange.CompactCentralizerNormalization
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.BaseChange.TwistedOrbitalConjugation

/-! # Common centralizer measures for regular cyclic induction -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.JacquetLanglands Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
variable {m d : ℕ} (b : Module.Basis (Fin d) F E)
local notation "G" => GeneralLinear (m * d) F
local notation "H" => GeneralLinear m E
local notation "ι" => restrictionEmbedding b m

variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
variable [T2Space (GeneralLinear (m * d) F)] [LocallyCompactSpace (GeneralLinear (m * d) F)]
  [SecondCountableTopology (GeneralLinear (m * d) F)]

/-- The normalized centralizer measures have the same pushforward to the base group. -/
theorem map_restrictionCentralizer_haar [FiniteDimensional F E] [IsModuleTopology F E]
    (γ : H) (hγ : IsRegularSemisimple (ι γ))
    (kH : HasLargestCompactOpenSubgroup (glCentralizer γ))
    (kG : HasLargestCompactOpenSubgroup (glCentralizer (ι γ))) :
    Measure.map (fun t : glCentralizer γ => ι t.val) kH.haar =
      Measure.map (fun t : glCentralizer (ι γ) => t.val) kG.haar := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space E := (finiteAlgebraTopology F E).1
  let e := restrictionCentralizerEquiv b γ hγ
  let j : glCentralizer (ι γ) → G := Subtype.val
  have hclosed := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id (ι γ)
  let : LocallyCompactSpace (glCentralizer (ι γ)) := hclosed.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer (ι γ)) := IsEmbedding.subtypeVal.secondCountableTopology
  have he : Measurable (e : glCentralizer γ → glCentralizer (ι γ)) := e.continuous.measurable
  have hj : Measurable j := measurable_subtype_coe
  change Measure.map (j ∘ e) kH.haar = Measure.map j kG.haar
  rw [← Measure.map_map hj he, kH.map_haar kG e]

private theorem map_normalizedHaar_conj
    {z z' : G} (x : G) (hx : z' = twistedConj (MonoidHom.id G) x z)
    (k : HasLargestCompactOpenSubgroup (glCentralizer z))
    (k' : HasLargestCompactOpenSubgroup (glCentralizer z')) :
    Measure.map (fun t : glCentralizer z' => t.val) k'.haar =
      Measure.map (fun t : glCentralizer z => x⁻¹ * t.val * x) k.haar := by
  subst z'
  let e := twistedCentralizerConj (MonoidHom.id G) z x
  have hclosed := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id
    (twistedConj (MonoidHom.id G) x z)
  let : LocallyCompactSpace (glCentralizer (twistedConj (MonoidHom.id G) x z)) :=
    hclosed.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer (twistedConj (MonoidHom.id G) x z)) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have he : Measurable (e : glCentralizer z → glCentralizer (twistedConj (MonoidHom.id G) x z)) :=
    e.continuous.measurable
  rw [← k.map_haar k' e, Measure.map_map measurable_subtype_coe he]
  congr 1

/-- Normalized measures on the two extension centralizers are related by conjugation
in the base group whenever the restricted elements are conjugate. -/
theorem map_restrictionCentralizer_haar_conj [FiniteDimensional F E] [IsModuleTopology F E]
    {γ γ' : H} (hγ : IsRegularSemisimple (ι γ)) (hγ' : IsRegularSemisimple (ι γ'))
    (x : G) (hx : ι γ' = x⁻¹ * ι γ * x)
    (k : HasLargestCompactOpenSubgroup (glCentralizer γ))
    (k' : HasLargestCompactOpenSubgroup (glCentralizer γ'))
    (l : HasLargestCompactOpenSubgroup (glCentralizer (ι γ)))
    (l' : HasLargestCompactOpenSubgroup (glCentralizer (ι γ'))) :
    Measure.map (fun t : glCentralizer γ' => ι t.val) k'.haar =
      Measure.map (fun t : glCentralizer γ => x⁻¹ * ι t.val * x) k.haar := by
  let f : G → G := fun a => x⁻¹ * a * x
  have hf : Measurable f := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space E := (finiteAlgebraTopology F E).1
  have hι : Measurable (fun t : glCentralizer γ => ι t.val) :=
    ((isClosedEmbedding_restrictionEmbedding b).continuous.comp continuous_subtype_val).measurable
  calc
    _ = Measure.map (fun t : glCentralizer (ι γ') => t.val) l'.haar :=
      map_restrictionCentralizer_haar b γ' hγ' k' l'
    _ = Measure.map (fun t : glCentralizer (ι γ) => f t.val) l.haar :=
      map_normalizedHaar_conj x hx l l'
    _ = Measure.map f (Measure.map (fun t : glCentralizer (ι γ) => t.val) l.haar) :=
      (Measure.map_map hf measurable_subtype_coe).symm
    _ = _ := by
      rw [← map_restrictionCentralizer_haar b γ hγ k l, Measure.map_map hf hι]
      rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private theorem kappaOrbitalIntegral_smul (κ : Fˣ →* Circle) (z : G)
    (ν : Measure (LeftQuotient (glCentralizer z))) (c : ℝ≥0) (φ : G → ℂ) :
    kappaOrbitalIntegral κ z (c • ν) φ = (c : ℝ) • kappaOrbitalIntegral κ z ν φ := by
  unfold kappaOrbitalIntegral
  split
  · exact integral_smul_nnreal_measure ..
  · simp

variable [T2Space (GeneralLinear m E)] [LocallyCompactSpace (GeneralLinear m E)]
  [SecondCountableTopology (GeneralLinear m E)]

/-- Matching for a common Haar measure on the two centralizers implies matching
for every common Haar measure and compatible quotient pair. -/
theorem KappaMatchAt.of_compatible [FiniteDimensional F E] [IsModuleTopology F E]
    {κ : Fˣ →* Circle} {σ : E ≃ₐ[F] E} {e₀ : E}
    {μG : Measure G} {μH : Measure H} {φ : G → ℂ} {f : H → ℂ} {γ : H}
    {τH : Measure (glCentralizer γ)} [τH.IsHaarMeasure] [τH.IsMulRightInvariant]
    {τG : Measure (glCentralizer (ι γ))} [τG.IsHaarMeasure] [τG.IsMulRightInvariant]
    {νH : Measure (LeftQuotient (glCentralizer γ))}
    {νG : Measure (LeftQuotient (glCentralizer (ι γ)))}
    (hH : IsCompatible (glCentralizer γ) μH τH νH)
    (hG : IsCompatible (glCentralizer (ι γ)) μG τG νG)
    (hmap : Measure.map (fun t : glCentralizer γ => ι t.val) τH =
      Measure.map (fun t : glCentralizer (ι γ) => t.val) τG)
    (heq : inductionTransferFactor b κ σ e₀ γ * kappaOrbitalIntegral κ (ι γ) νG φ =
      orbitalIntegral γ νH f) :
    KappaMatchAt b κ σ e₀ μG μH φ f γ := by
  intro τH' _ _ τG' _ _ νH' νG' hH' hG' hmap'
  have hcH := isClosed_twistedCentralizer (MonoidHom.id H) continuous_id γ
  have hcG := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id (ι γ)
  let : LocallyCompactSpace (glCentralizer γ) := hcH.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer γ) := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace (glCentralizer (ι γ)) := hcG.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer (ι γ)) := IsEmbedding.subtypeVal.secondCountableTopology
  let : τH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure τH
  let : τG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure τG
  let c := haarScalarFactor τH' τH
  have hc : 0 < c := haarScalarFactor_pos_of_isHaarMeasure τH' τH
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hscaleH : τH' = c • τH := isMulLeftInvariant_eq_smul τH' τH
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space E := (finiteAlgebraTopology F E).1
  have hι : Measurable (fun t : glCentralizer γ => ι t.val) :=
    ((isClosedEmbedding_restrictionEmbedding b).continuous.comp continuous_subtype_val).measurable
  have hj : MeasurableEmbedding (fun t : glCentralizer (ι γ) => t.val) :=
    MeasurableEmbedding.subtype_coe hcG.measurableSet
  have hscaleG : τG' = c • τG := by
    apply hj.map_injective
    rw [← hmap', hscaleH, Measure.map_smul _ hι.aemeasurable,
      Measure.map_smul _ hj.measurable.aemeasurable, hmap]
  rw [hH.eq_smul_of_subgroup_smul hcH hH' hscaleH,
    hG.eq_smul_of_subgroup_smul hcG hG' hscaleG, orbitalIntegral,
    twistedOrbitalIntegral_smul_measure, kappaOrbitalIntegral_smul, mul_smul_comm] at heq
  exact smul_right_injective ℂ hc' heq

end Langlands.BaseChange
