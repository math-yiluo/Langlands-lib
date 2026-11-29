import Langlands.BaseChange.RegularOrbitalProfileExistence
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.BaseChange.CyclicAlgebraTopology
import Langlands.BaseChange.TwistedCharacter
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientMass
import Langlands.Representation.Hecke.TestFunction

/-!
# Test functions with prescribed small support and nonzero σ-orbital integrals

For a cyclic algebra `E` over a nonarchimedean local field `F` of characteristic zero, every
σ-regular `δ₀ ∈ GL_n(E)` and every neighbourhood `O` of `δ₀`, the module constructs a
Schwartz–Bruhat function supported in `O ∩ G(E)_{σ-r}` whose σ-orbital integrals are nonzero on a
neighbourhood of `δ₀`, for every choice of compatible measures (`sigmaRegularIsolation`). It also
proves that the nonvanishing of a σ-orbital integral at a point does not depend on the choice of
compatible measures (`sigmaOrbitalIntegral_ne_zero_iff_of_isCompatible`). See the paired
Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Set MeasureTheory _root_.Topology
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Topology (IsLocallyProfinite)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

/-- **Isolating test functions at σ-regular points.** For a nonarchimedean local field `F` of
characteristic zero, a cyclic `F`-algebra `E` of group `⟨σ⟩` of order `l` with its module topology,
and `n : ℕ`, with `GL_n(E)` given its Borel σ-algebra: for every Haar measure `μ` on `GL_n(E)`,
every σ-regular `δ₀ ∈ GL_n(E)` and every neighbourhood `O` of `δ₀`, there is a Schwartz–Bruhat
function `φ` supported in `O` and in the σ-regular set, and a neighbourhood `U` of `δ₀`, such that
at every `δ ∈ U`, for every right-invariant Haar measure `μδ` on the σ-centralizer `G^σ_δ(F)` and
every quotient measure `νδ` on `G^σ_δ(F) \ GL_n(E)` compatible with `μ` and `μδ`, the σ-orbital
integral `∫ φ(x⁻¹ δ x^σ) dνδ(x)` is nonzero. -/
def SigmaRegularIsolationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [CommRing E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ),
    (hE : IsCyclicAlgebra σ l) →
    haveI : Module.Finite F E := hE.1
    haveI := generalLinear_t2Space_of_finite F E n
    haveI := generalLinear_locallyCompactSpace_of_finite F E n
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E n
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure] (δ₀ : GeneralLinear n E),
      IsSigmaRegular σ l δ₀ → ∀ O ∈ 𝓝 δ₀,
        ∃ (φ : SchwartzBruhat (GeneralLinear n E)),
          Function.support ⇑φ ⊆ O ∧ IsSigmaRegularSupported σ l ⇑φ ∧
          ∃ U ∈ 𝓝 δ₀, ∀ δ ∈ U,
            ∀ (μδ : Measure (sigmaCentralizer σ n δ)) [μδ.IsHaarMeasure]
              [μδ.IsMulRightInvariant] (νδ : Measure (LeftQuotient (sigmaCentralizer σ n δ))),
              IsCompatible (sigmaCentralizer σ n δ) μ μδ νδ →
                sigmaOrbitalIntegral σ n δ νδ ⇑φ ≠ 0

section Scaling

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [SecondCountableTopology F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E] [Module.Finite F E] {σ : E ≃ₐ[F] E} {n : ℕ}
  [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

/-- The nonvanishing of a σ-orbital integral at `δ` does not depend on the compatible measures:
two right-invariant Haar measures on the σ-centralizer differ by a positive factor, and so do the
quotient measures compatible with them and the same ambient measure. -/
theorem sigmaOrbitalIntegral_ne_zero_iff_of_isCompatible
    {μ : Measure (GeneralLinear n E)} {δ : GeneralLinear n E}
    (μ₁ μ₂ : Measure (sigmaCentralizer σ n δ)) [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant]
    [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    {ν₁ ν₂ : Measure (LeftQuotient (sigmaCentralizer σ n δ))}
    (h₁ : IsCompatible (sigmaCentralizer σ n δ) μ μ₁ ν₁)
    (h₂ : IsCompatible (sigmaCentralizer σ n δ) μ μ₂ ν₂) (f : GeneralLinear n E → ℂ) :
    sigmaOrbitalIntegral σ n δ ν₁ f ≠ 0 ↔ sigmaOrbitalIntegral σ n δ ν₂ f ≠ 0 := by
  have : SecondCountableTopology (GeneralLinear n E) :=
    generalLinear_secondCountable_of_finiteAlgebra (F := F) (E := E) n
  have hC : IsClosed (sigmaCentralizer σ n δ : Set (GeneralLinear n E)) :=
    isClosed_twistedCentralizer (entrywiseAut σ n) (continuous_entrywiseAut σ n) _
  have : LocallyCompactSpace (sigmaCentralizer σ n δ) := hC.locallyCompactSpace
  have : SecondCountableTopology (sigmaCentralizer σ n δ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨c, hc0, hcμ⟩ := exists_eq_smul_of_isMulRightInvariant μ₁ μ₂
  have hν : c • ν₂ = (1 : NNReal) • ν₁ :=
    h₁.smul_eq_smul hC h₂ (one_smul _ _).symm hcμ
  rw [one_smul] at hν
  rw [← hν, sigmaOrbitalIntegral, sigmaOrbitalIntegral, twistedOrbitalIntegral_smul_measure]
  constructor
  · intro hne h0
    exact hne (by rw [h0, smul_zero])
  · intro hne h0
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact hc0 (by exact_mod_cast h1)
    · exact hne h1

end Scaling

open scoped ComplexOrder in
/-- Proof of `SigmaRegularIsolationStatement`: the characteristic function of a compact open
neighbourhood `C ⊆ O ∩ G(E)_{σ-r}` of `δ₀`. At `δ ∈ C` its σ-orbital integral for the measures of
a regular orbital profile is the integral of a nonnegative integrable function equal to `1` on the
image of the open set `{x | x⁻¹ δ x^σ ∈ C} ∋ 1` in the coset space, which has positive measure. -/
theorem sigmaRegularIsolation : SigmaRegularIsolationStatement.{u, v} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  have : Module.Finite F E := hE.1
  have := generalLinear_t2Space_of_finite F E n
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_totallyDisconnectedSpace_of_finite F E n
  let _ : MeasurableSpace (GeneralLinear n E) := borel _
  have _ : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro μ _ δ₀ hδ₀ O hO
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  obtain ⟨mF, mE, pF, pE, dF, dE, -, -⟩ :=
    regularOrbitalProfileExistence F E σ l n hE (Measure.haar : Measure (GeneralLinear n F)) μ
  let : T2Space F := LocalFieldTopology.t2Space F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  have hG : IsLocallyProfinite (GeneralLinear n E) :=
    generalLinear_isLocallyProfinite_of_finiteAlgebra (F := F) n
  let R : Set (GeneralLinear n E) := {δ | IsSigmaRegular σ l δ}
  have hR : IsOpen R := dE.isOpen
  obtain ⟨C, hδ₀C, hCo, hCc, hCOR⟩ := hG.2 δ₀ (O ∩ R) (Filter.inter_mem hO (hR.mem_nhds hδ₀))
  have hCcl : IsClopen C := ⟨hCc.isClosed, hCo⟩
  let φ := Hecke.TestFunction.characteristic hCcl hCc
  have hsupp : Function.support ⇑φ = C := Hecke.TestFunction.support_characteristic hCcl hCc
  have hφR : Function.support ⇑φ ⊆ R := hsupp ▸ fun x hx => (hCOR hx).2
  have hθ : Continuous (entrywiseAut σ n) := continuous_entrywiseAut σ n
  refine ⟨φ, hsupp ▸ fun x hx => (hCOR hx).1, fun δ hδ => hφR hδ, C, hCo.mem_nhds hδ₀C, ?_⟩
  intro δ hδC μδ _ _ νδ hc
  let r : {δ : GeneralLinear n E // IsSigmaRegular σ l δ} := ⟨δ, (hCOR hδC).2⟩
  let μr : Measure (sigmaCentralizer σ n δ) := mE.centralizer r
  let νr : Measure (LeftQuotient (sigmaCentralizer σ n δ)) := mE.quotient r
  have : μr.IsHaarMeasure := mE.haar r
  have : μr.IsMulRightInvariant := mE.rightInvariant r
  have hcr : IsCompatible (sigmaCentralizer σ n δ) μ μr νr := mE.compatible r
  rw [sigmaOrbitalIntegral_ne_zero_iff_of_isCompatible (F := F) μδ μr hc hcr]
  -- Positivity for the profile measures.
  have : νr.IsOpenPosMeasure := hcr.isOpenPosMeasure
  let g := twistedOrbitFunction (entrywiseAut σ n) δ (⇑φ)
  have hgi : Integrable g νr := dE.integrable r φ hφR
  have hg01 (q : LeftQuotient (sigmaCentralizer σ n δ)) : g q = ((g q).re : ℂ) ∧ 0 ≤ (g q).re := by
    induction q using Quotient.inductionOn with
    | h x =>
      show φ (x⁻¹ * δ * entrywiseAut σ n x) =
          ((φ (x⁻¹ * δ * entrywiseAut σ n x)).re : ℂ) ∧
        0 ≤ (φ (x⁻¹ * δ * entrywiseAut σ n x)).re
      rw [Hecke.TestFunction.characteristic_apply]
      by_cases hx : x⁻¹ * δ * entrywiseAut σ n x ∈ C
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
  let W : Set (GeneralLinear n E) := (fun x => x⁻¹ * δ * entrywiseAut σ n x) ⁻¹' C
  have hWo : IsOpen W :=
    hCo.preimage (((continuous_inv.mul continuous_const).mul hθ))
  have h1W : (1 : GeneralLinear n E) ∈ W := by
    change (1 : GeneralLinear n E)⁻¹ * δ * entrywiseAut σ n 1 ∈ C
    simpa using hδC
  let Q := leftQuotientMap (sigmaCentralizer σ n δ) '' W
  have hQo : IsOpen Q := (leftQuotient_isOpenQuotientMap _).isOpenMap W hWo
  have hQne : Q.Nonempty := ⟨_, 1, h1W, rfl⟩
  have hQsupp : Q ⊆ Function.support fun q => (g q).re := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x⁻¹ * δ * entrywiseAut σ n x ∈ C := hx
    change (φ (x⁻¹ * δ * entrywiseAut σ n x)).re ≠ 0
    rw [Hecke.TestFunction.characteristic_apply, Set.indicator_of_mem hx']
    simp
  have hpos : 0 < ∫ q, (g q).re ∂νr := by
    rw [integral_pos_iff_support_of_nonneg (fun q => (hg01 q).2) hgi.re]
    exact lt_of_lt_of_le (hQo.measure_pos νr hQne) (measure_mono hQsupp)
  have heq : sigmaOrbitalIntegral σ n δ νr ⇑φ = ((∫ q, (g q).re ∂νr : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    change ∫ q, g q ∂νr = _
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => (hg01 q).1)
  rw [heq]
  exact_mod_cast hpos.ne'

end Langlands.BaseChange
