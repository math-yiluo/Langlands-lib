import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Shimura.Unitary.KottwitzRegularOrbitalHaar
import Langlands.Shimura.Unitary.KottwitzSplitChartCoordinates
import Langlands.Shimura.Unitary.KottwitzSplitChartRegularExtraction
import Langlands.Shimura.Unitary.KottwitzSplitChartRegularWitnessStatement

/-! # Witnesses for regular orbital matching at split charts -/

noncomputable section

open NumberField MeasureTheory Topology
open scoped TensorProduct

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.QuotientIntegration
open GroupScheme

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local instance] baseField_properSpace

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

private theorem exists_regularOrbitalMeasures {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (τ : G →* G) (hτ : Continuous τ)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {X : Set G} (m : ∀ x : X, Measure (twistedCentralizer τ (x : G)))
    (hHaar : ∀ x, (m x).IsHaarMeasure) (hRight : ∀ x, (m x).IsMulRightInvariant) :
    ∃ o : RegularOrbitalMeasures τ μ X, o.centralizer = m := by
  have hquot (x : X) : let _ := hRight x; CompatibleMeasureExists (twistedCentralizer τ x.val) μ (m x) := by
    let H := twistedCentralizer τ x.val
    have hH := isClosed_twistedCentralizer_of_continuous τ hτ x.val
    have : LocallyCompactSpace H := hH.locallyCompactSpace
    have : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
    have := hHaar x
    have := hRight x
    exact compatibleMeasureExists H hH μ (m x)
  let o : RegularOrbitalMeasures τ μ X :=
    { centralizer := m
      quotient := fun x => (hquot x).choose
      haar := hHaar
      rightInvariant := hRight
      compatible := fun x => (hquot x).choose_spec }
  exact ⟨o, rfl⟩

/-- Every regular semisimple reference point of a split chart admits representatives,
compatible orbital measures, and a common quasi-split model and tangent normalization. -/
theorem splitChartRegularOrbitalWitness :
    SplitChartRegularOrbitalWitnessStatement.{u, v, w, uU} := by
  classical
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ nfun j D gamma G idG X Y hreg
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  let := D.extensionAlgebra
  let := D.extensionScalarTower
  have hX := stableClassIsConjugacyClassAt_of_split hsplit D.geometric gamma hreg
  have hY := normFibreIsTwistedClassAt_of_split hsplit D gamma hreg
  let x₀ : X := ⟨gamma, isStablyConjugate_refl gamma⟩
  refine ⟨⟨ConjugacyRepresentatives.ofSingleClass x₀ (fun x => hX gamma x x₀.2 x.2)⟩, ?_, ?_⟩
  · by_cases h : Nonempty Y
    · obtain ⟨δ⟩ := h
      exact ⟨ConjugacyRepresentatives.ofSingleClass δ (fun δ' => hY δ δ' δ.2 δ'.2)⟩
    · have : IsEmpty Y := not_nonempty_iff.mp h
      exact ⟨ConjugacyRepresentatives.ofIsEmpty⟩
  intro mF mU hHF hHU hRF hRU _ _
  have hgamma := separable_chart_of_isRegularSemisimple D.geometric hreg
  have hconj (x : X) : ∃ g : G, g * gamma * g⁻¹ = (x : G) := by
    obtain ⟨k, -, hk⟩ := hX gamma x x₀.2 x.2
    refine ⟨k⁻¹, ?_⟩
    change k⁻¹ * gamma * (k⁻¹)⁻¹ = (x : LocalPoints σ (rationalPrimePlace p))
    simpa only [inv_inv, MonoidHom.id_apply] using hk
  choose g hg using hconj
  have hnorm (δ : Y) := exists_conj_twistedConj_norm_eq_extendPoints D hsplit hreg x₀.2 δ.2
  choose h hh hN hC using hnorm
  let I := regularChartCentralizerModel c gamma hsplit (fun q => hgamma q.1)
  let Q := regularChartQuasiSplitCentralizer c gamma (fun q => hgamma q.1)
  let IF := fun x : X => I.conj (hg x)
  let IU := fun δ : Y => I.ofExactNorm D hsplit hgamma (hN δ) (hC δ)
  obtain ⟨R⟩ := nonempty_referenceCentralizerHaar hgamma
  have hmeasureF (x : X) := R.exists_associatedOrdinaryHaar (hg x)
  have hmeasureU (δ : Y) := R.exists_associatedTwistedHaar hsplit hgamma (hh δ) (hN δ) (hC δ)
  choose μF hμF using hmeasureF
  choose μU hμU using hmeasureU
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution (BaseField p)
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
  have := points_secondCountableTopology σ.rationalInvolution (BaseField p)
  have := extension_isTopologicalRing D
  have := D.extension.localData.fieldT2
  have : LocallyCompactSpace D.extension.field.Carrier :=
    D.extension.localData.localField.toLocallyCompactSpace
  have := D.extension.localData.moduleTopology
  have : SecondCountableTopology D.extension.field.Carrier :=
    secondCountable_of_isModuleTopology (Padic p) D.extension.field.Carrier
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution D.extension.field.Carrier
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution D.extension.field.Carrier
  have := points_secondCountableTopology σ.rationalInvolution D.extension.field.Carrier
  obtain ⟨oF, hoF⟩ := exists_regularOrbitalMeasures idG continuous_id mF μF
    (fun x => (hμF x).1) (fun x => (hμF x).2.1)
  obtain ⟨oU, hoU⟩ := exists_regularOrbitalMeasures D.twist (continuous_twist D) mU μU
    (fun δ => (hμU δ).1) (fun δ => (hμU δ).2.1)
  exact ⟨oF, oU, R.volume, Q, IF, IU,
    fun _ => AutomorphicAction.IsEtaleInnerForm.refl Q.action,
    fun _ => AutomorphicAction.IsEtaleInnerForm.refl Q.action, hoF ▸ hμF, hoU ▸ hμU⟩

end Langlands.Shimura.KottwitzLocal
