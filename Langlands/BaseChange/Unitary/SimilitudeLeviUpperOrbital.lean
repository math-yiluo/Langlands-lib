import Langlands.BaseChange.Unitary.SimilitudeLeviLinearOrbital

/-! # The twisted orbital integral of a leading linear test -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open MeasureTheory Langlands.GeneralLinear Langlands.Unramified Langlands.TraceFormula
open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.QuotientIntegration Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

attribute [local instance high] generalLinearBorel leftQuotientMeasurableSpace
attribute [local instance] generalLinear_borelSpace leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_locallyCompactSpace

namespace OrbitalMeasuresAt

/-- Transport a chosen Haar measure to a closed twisted centralizer and
complete it to orbital measures for the given two-sided ambient Haar. -/
theorem exists_of_equiv {R G : Type*} [Group R] [Group G] [TopologicalSpace R]
    [TopologicalSpace G] [IsTopologicalGroup R] [IsTopologicalGroup G]
    [MeasurableSpace R] [BorelSpace R] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {θ : G →* G} {δ : G} (hθ : Continuous θ)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ρ : Measure R) [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant]
    (e : R ≃ₜ* twistedCentralizer θ δ) :
    ∃ n : OrbitalMeasuresAt θ μ δ, n.centralizer = ρ.map e := by
  let A := twistedCentralizer θ δ
  have hA := isClosed_twistedCentralizer θ hθ δ
  let : LocallyCompactSpace A := hA.locallyCompactSpace
  let : SecondCountableTopology A := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let κ : Measure A := ρ.map e
  have hκ : κ.IsHaarMeasure := e.isHaarMeasure_map ρ
  have hr : κ.IsMulRightInvariant := isMulRightInvariant_map e ρ
  obtain ⟨ν, hc⟩ := compatibleMeasureExists A hA μ κ
  exact ⟨⟨κ, ν, hκ, hr, hc⟩, rfl⟩

variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K] {k : ℕ} (D : UnramifiedEtaleCoordinates K)
  {σ : D.L ≃ₐ[K] D.L} {l : ℕ}

private local instance : T2Space K := (LocalFieldData.ofInstances K).fieldT2

/-- The measure data at an upper linear block, in the cyclic coefficient algebra. -/
abbrev EtaleOrbit (σ : D.L ≃ₐ[K] D.L) (δ : GeneralLinear k D.L) :=
  OrbitalMeasuresAt (entrywiseAut σ k).toMonoidHom (etaleIntegralLinearHaar D k) δ

set_option maxHeartbeats 1200000 in
/-- Prescribing a conjugator of the norm determines a transport of the field
measure that simultaneously compares all concordant Schwartz–Bruhat pairs. -/
theorem exists_etaleOrbit (hσ : IsCyclicAlgebra σ l) {x : GeneralLinear k K}
    (hx : IsRegularSemisimple x) (m : FieldOrbit x) {δ : GeneralLinear k D.L}
    (z : GeneralLinear k D.L) (hz : z⁻¹ * cyclicNorm σ l δ * z = baseChange K D.L k x) :
    ∃ n : EtaleOrbit D σ δ,
      n.centralizer.map Subtype.val = m.centralizer.map
        (fun a => z * baseChange K D.L k a.val * z⁻¹) ∧
      ∀ (φ : SchwartzBruhat (GeneralLinear k D.L)) (f : SchwartzBruhat (GeneralLinear k K)),
        AreConcordant σ l (baseIntegralLinearHaar K k) (etaleIntegralLinearHaar D k) φ f →
        Integrable (twistedOrbitFunction (entrywiseAut σ k).toMonoidHom δ φ) n.quotient ∧
        twistedOrbitalIntegral (entrywiseAut σ k).toMonoidHom δ n.quotient φ =
          orbitalIntegral x m.quotient f := by
  let := D.isModuleTopology
  let := D.linear_locallyCompactSpace k
  let := D.linear_secondCountableTopology k
  let T (i : D.I) : T2Space (D.B i) := (D.localData i).fieldT2
  let : T2Space D.L := inferInstanceAs (T2Space (∀ i, D.B i))
  let θ := (entrywiseAut σ k).toMonoidHom
  let e := D.normAssociatedCentralizerEquiv hσ hx z hz
  have := m.haar
  have := m.rightInvariant
  have : (etaleIntegralLinearHaar D k).IsMulRightInvariant := D.integralLinearHaar_isMulRightInvariant k
  obtain ⟨n, hn⟩ := exists_of_equiv (θ := θ) (continuous_entrywiseAut_of_isModuleTopology σ k)
    (etaleIntegralLinearHaar D k) m.centralizer e
  refine ⟨n, ?_, ?_⟩
  · have he : Measurable (⇑e) := e.continuous.measurable
    rw [hn, Measure.map_map measurable_subtype_coe he]
    rfl
  · intro φ f h
    have := n.rightInvariant
    have H := D.twistedMatchingVia_of_areConcordant hσ hx z hz h
      f.continuous f.hasCompactSupport φ.continuous φ.hasCompactSupport
      m.centralizer n.centralizer m.quotient n.quotient m.compatible n.compatible hn.symm
    exact ⟨H.2.1, H.2.2.symm⟩

end OrbitalMeasuresAt

namespace UnramifiedSimilitudeDatum

open OrbitalMeasuresAt SimilitudeModel

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
  (hE : IsField E.base.M) (w : E.base.unitary.W) {k r : ℕ}

local notation "K" => E.base.unitary.B w
local notation "KT" => CharZeroLocalField.topologicalData K
local notation "D" => E.coefficientCoordinates hE w
local notation "σ" => E.coefficientGenerator hE w

set_option maxHeartbeats 1800000 in
/-- For a fixed leading norm conjugator the same quotient measure works for
all upper double cosets. Their integrals evaluate the transferred tests. -/
theorem exists_upperLeadingOrbit {x : GeneralLinear k (E.base.unitary.B w)}
    (hx : IsRegularSemisimple x) (m : FieldOrbit x) (hk : k = r + 1)
    {δ : GeneralLinear k E.upper.M} (z : GeneralLinear k E.upper.M)
    (hz : z⁻¹ * (show GeneralLinear k E.upper.M from cyclicNorm σ E.degree δ) * z = Langlands.BaseChange.baseChange K (D).L k x) :
    ∃ a : OrbitalMeasuresAt (E.linearBlockAction k).toMonoidHom
        (Measure.haarMeasure (levelPositiveCompacts (E.upper.linearBlockLevel k))) δ,
      a.centralizer.map Subtype.val = m.centralizer.map
        (fun t => z * (show GeneralLinear k E.upper.M from Langlands.BaseChange.baseChange K (D).L k t.val) * z⁻¹) ∧
      ∀ g : GeneralLinear k E.upper.M,
        Integrable (twistedOrbitFunction (E.linearBlockAction k).toMonoidHom δ
          (levelDoubleCoset (E.upper.linearBlockLevel k) g)) a.quotient ∧
        twistedOrbitalIntegral (E.linearBlockAction k).toMonoidHom δ a.quotient
          (levelDoubleCoset (E.upper.linearBlockLevel k) g) =
          sphericalOrbital hx m hk (E.transferredLeadingTest hE w hk g) := by
  subst k
  obtain ⟨a, ha, hu⟩ := exists_etaleOrbit D (E.coefficientGenerator_cyclic hE w) hx m z hz
  refine ⟨a, ha, fun g => ?_⟩
  let t := E.transferredLeadingTest hE w rfl g
  let f := suppliedSphericalTest KT r t
  have hf : ⇑f = sphericalValue r t := funext (suppliedSphericalTest_apply KT r t)
  have hc := E.areConcordant_transferredLeadingTest hE w g
  let φ := levelDoubleCoset (E.upper.linearBlockLevel (r + 1)) g
  have h := hu φ f
    (by rw [hf]; exact hc)
  rw [hf] at h
  exact h

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
