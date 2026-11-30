import Langlands.BaseChange.SigmaEllipticOrbitalNonvanishing

/-! # Persistence of twisted orbital nonvanishing at a σ-elliptic point -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Topology (IsLocallyProfinite)
open SigmaLiftCharacterIdentity (coefficients coefficients_cyclicNorm_conj continuous_coefficients
  continuous_cyclicNorm continuous_entrywiseAut)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

set_option maxHeartbeats 1600000 in
/-- A nonzero orbital integral at one σ-elliptic point persists throughout an open
neighborhood, with compatible centralizer and quotient measures at each point. -/
theorem exists_isOpen_sigmaElliptic_orbital_ne_zero_of_point
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] {σ : E ≃ₐ[F] E} {l n : ℕ}
    (hE : IsCyclicAlgebra σ l)
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure] (φ : SchwartzBruhat (GeneralLinear n E))
    (δ : GeneralLinear n E) (hδ : IsSigmaElliptic σ l δ)
    (μδ : Measure (sigmaCentralizer σ n δ)) [μδ.IsHaarMeasure] [μδ.IsMulRightInvariant]
    (νδ : Measure (LeftQuotient (sigmaCentralizer σ n δ)))
    (hνδ : IsCompatible _ μ μδ νδ) (hδne : sigmaOrbitalIntegral σ n δ νδ φ ≠ 0) :
    ∃ U : Set (GeneralLinear n E), IsOpen U ∧ δ ∈ U ∧
      ∀ x ∈ U, IsSigmaElliptic σ l x ∧
        ∃ (μx : Measure (sigmaCentralizer σ n x)) (_ : μx.IsHaarMeasure)
          (_ : μx.IsMulRightInvariant) (νx : Measure (LeftQuotient (sigmaCentralizer σ n x))),
          IsCompatible _ μ μx νx ∧ sigmaOrbitalIntegral σ n x νx φ ≠ 0 := by
  let : Module.Finite F E := hE.1
  let : T2Space F := LocalFieldTopology.t2Space F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  let : T2Space E := (finiteAlgebraCoordinates (F := F) (E := E)).symm.t2Space
  have hG : IsLocallyProfinite (GeneralLinear n E) :=
    generalLinear_isLocallyProfinite_of_finiteAlgebra (F := F) n
  let : T2Space (GeneralLinear n E) := hG.t2Space
  let : LocallyCompactSpace (GeneralLinear n E) := hG.locallyCompactSpace
  let : SecondCountableTopology (GeneralLinear n E) :=
    generalLinear_secondCountable_of_finiteAlgebra (F := F) n
  let : MeasurableSpace (GeneralLinear n F) := borel _
  let : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : LocallyCompactSpace (GeneralLinear n F) := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  obtain ⟨-, m, -, p, -, d, -, -⟩ := regularOrbitalProfileExistence F E σ l n hE
    (Measure.haar : Measure (GeneralLinear n F)) μ
  have hconst := d.isLocallyConstant_twistedOrbitalIntegral hG
    (coefficients ∘ cyclicNorm σ l) (continuous_coefficients.comp (continuous_cyclicNorm σ l))
    (coefficients_cyclicNorm_conj hE.pow_eq_one)
    (fun r g hg => exists_twistedConj_of_cyclicNorm_coefficients_eq hE r.property hg) φ
  have hreg : IsSigmaRegular σ l δ := by
    obtain ⟨γ, hδγ, hγ⟩ := hδ
    exact ⟨γ, hδγ, hγ.isRegularSemisimple⟩
  let r : {x : GeneralLinear n E | IsSigmaRegular σ l x} := ⟨δ, hreg⟩
  obtain ⟨V, hVo, hrV, hV⟩ := hconst.exists_open r
  have hscale (s : {x : GeneralLinear n E | IsSigmaRegular σ l x})
      (μs : Measure (sigmaCentralizer σ n s)) [μs.IsHaarMeasure] [μs.IsMulRightInvariant]
      (νs : Measure (LeftQuotient (sigmaCentralizer σ n s))) (hs : IsCompatible _ μ μs νs) :
      sigmaOrbitalIntegral σ n s νs φ ≠ 0 ↔ sigmaOrbitalIntegral σ n s (m.quotient s) φ ≠ 0 := by
    let μs' : Measure (sigmaCentralizer σ n s) := m.centralizer s
    let : μs'.IsHaarMeasure := m.haar s
    let : μs'.IsMulRightInvariant := m.rightInvariant s
    have hcs : IsCompatible (sigmaCentralizer σ n s) μ μs' (m.quotient s) :=
      m.compatible s
    obtain ⟨c, hc, h⟩ := exists_twistedOrbitalIntegral_eq_smul_of_isCompatible
      (entrywiseAut σ n) (continuous_entrywiseAut σ n) (s : GeneralLinear n E) hs hcs
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have hφ : sigmaOrbitalIntegral σ n s νs φ =
        (c : ℝ) • sigmaOrbitalIntegral σ n s (m.quotient s) φ := h φ
    rw [hφ]
    exact ⟨fun hne hz => hne (by rw [hz, smul_zero]), smul_ne_zero hc'⟩
  have hrne : sigmaOrbitalIntegral σ n r (m.quotient r) φ ≠ 0 :=
    (hscale r μδ νδ hνδ).mp hδne
  refine ⟨Subtype.val '' V ∩ {x | IsSigmaElliptic σ l x},
    (d.isOpen.isOpenMap_subtype_val V hVo).inter (isOpen_setOf_isSigmaElliptic hE n),
    ⟨⟨r, hrV, rfl⟩, hδ⟩, ?_⟩
  rintro _ ⟨⟨s, hsV, rfl⟩, hsEll⟩
  refine ⟨hsEll, m.centralizer s, m.haar s, m.rightInvariant s, m.quotient s,
    m.compatible s, ?_⟩
  rw [show sigmaOrbitalIntegral σ n s (m.quotient s) φ =
    sigmaOrbitalIntegral σ n r (m.quotient r) φ from hV s hsV]
  exact hrne

end Langlands.BaseChange
