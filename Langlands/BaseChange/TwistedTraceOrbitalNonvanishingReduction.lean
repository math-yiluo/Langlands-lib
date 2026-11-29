import Langlands.BaseChange.ConcordanceLocallyConstantOfProfiles
import Langlands.BaseChange.RegularOrbitalProfileExistence
import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction
import Langlands.BaseChange.TwistedTraceOrbitalNonvanishingStatement
import Langlands.TraceFormula.NormOneThreePlaceOrbital

/-!
# Nonzero σ-orbital integrals on an open set from local integrability of twisted characters

The module proves that `TwistedCharacterLocalIntegrabilityStatement` implies
`TwistedTraceOrbitalNonvanishingStatement`, at the same universe parameters. Along the way it
proves that the normalized σ-orbital integrals of an arbitrary Schwartz–Bruhat function, for the
measures of a regular orbital profile, are locally constant on the σ-regular set
(`isLocallyConstant_sigmaOrbitalIntegral_of_profileData`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Set MeasureTheory _root_.Topology
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Topology (IsLocallyProfinite isLocallyProfinite_of_mathlib)
open SigmaLiftCharacterIdentity (coefficients coefficients_conj coefficients_associated
  coefficients_cyclicNorm_conj charpoly_eq_of_baseChange_coefficients continuous_coefficients
  continuous_cyclicNorm)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uW

section InvariantCutoff

variable {G B A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace B] [TopologicalSpace A] [T2Space A]
  {θ : G →* G} {μ : Measure G} {R : Set G}
  {m : RegularOrbitalMeasures θ μ R} {p : R → B}

/-- Local constancy of the normalized orbital integrals of a regular orbital profile extends from
regularly supported tests to arbitrary tests, given a continuous invariant `a : G → A` whose
fibres through points of `R` are single twisted orbits: near a point of `R`, cut the test off
along the clopen invariant set `a⁻¹(a(K))` for a compact open `K ⊆ R`. -/
private theorem isLocallyConstant_twistedOrbitalIntegral_of_invariantCutoff
    (d : RegularOrbitalProfileData m p) (hG : IsLocallyProfinite G)
    (a : G → A) (ha : Continuous a)
    (hinv : ∀ (x g : G), a (twistedConj θ x g) = a g)
    (hfiber : ∀ (r : R) (g : G), a g = a r → ∃ x : G, twistedConj θ x (r : G) = g)
    (f : SchwartzBruhat G) :
    IsLocallyConstant (fun r : R => twistedOrbitalIntegral θ (r : G) (m.quotient r) f) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro r
  obtain ⟨K, hrK, hKo, hKc, hKR⟩ := hG.2 (r : G) R (d.isOpen.mem_nhds r.property)
  let C := a ⁻¹' (a '' K)
  have hCc : IsClosed C := (hKc.image ha).isClosed.preimage ha
  have hCsat : C = ⋃ x : G, twistedConj θ x '' K := by
    ext g
    constructor
    · rintro ⟨k, hk, hkg⟩
      obtain ⟨x, hx⟩ := hfiber ⟨k, hKR hk⟩ g hkg.symm
      exact mem_iUnion.mpr ⟨x, k, hk, hx⟩
    · intro hg
      obtain ⟨x, k, hk, rfl⟩ := mem_iUnion.mp hg
      exact ⟨k, hk, (hinv x k).symm⟩
  have hCo : IsOpen C := by
    rw [hCsat]
    exact isOpen_iUnion fun x =>
      ((isOpenMap_mul_right (θ x)).comp (isOpenMap_mul_left x⁻¹)) K hKo
  have hCR : C ⊆ R := by
    intro g hg
    obtain ⟨x, k, hk, rfl⟩ := mem_iUnion.mp (hCsat ▸ hg)
    obtain ⟨s, hs, -⟩ := d.orbit ⟨k, hKR hk⟩ x
    exact hs ▸ s.property
  have hrC : (r : G) ∈ C := ⟨r, hrK, rfl⟩
  let fC : G → ℂ := C.indicator f
  have hfl : IsLocallyConstant fC := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    by_cases hx : x ∈ C
    · have hf := (IsLocallyConstant.iff_eventually_eq _).1 f.locallyConstant x
      filter_upwards [hCo.mem_nhds hx, hf] with y hy hfy
      simpa only [fC, Set.indicator_of_mem hy, Set.indicator_of_mem hx] using hfy
    · filter_upwards [hCc.isOpen_compl.mem_nhds hx] with y hy
      simp only [fC, Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  have hfs : Function.support fC ⊆ Function.support f := by
    intro x hx
    by_contra hz
    exact hx (Set.indicator_apply_eq_zero.mpr fun _ => by simpa [Function.mem_support] using hz)
  let f' : SchwartzBruhat G := ⟨fC, hfl, f.hasCompactSupport.mono hfs⟩
  have hf' : Function.support f' ⊆ R := fun _ hx => hCR (Set.support_indicator_subset hx)
  have hval (s : R) (hs : (s : G) ∈ C) :
      twistedOrbitalIntegral θ (s : G) (m.quotient s) f' =
      twistedOrbitalIntegral θ (s : G) (m.quotient s) f := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      have hx : twistedConj θ x (s : G) ∈ C := by
        change a (twistedConj θ x (s : G)) ∈ a '' K
        rwa [hinv]
      exact Set.indicator_of_mem hx _
  obtain ⟨U, hUo, hrU, hU⟩ := (d.locallyConstant f' hf').exists_open r
  refine ⟨U ∩ Subtype.val ⁻¹' C, hUo.inter (hCo.preimage continuous_subtype_val),
    ⟨hrU, hrC⟩, fun s hs => ?_⟩
  rw [← hval s hs.2, ← hval r hrC]
  exact hU s hs.1

end InvariantCutoff

section Fibers

variable {F : Type u} {E : Type v} [Field F] [CommRing E] [Algebra F E]
  {n l : ℕ} {σ : E ≃ₐ[F] E}

/-- Two regular semisimple elements of `GL_n(F)` with the same characteristic coefficients are
conjugate. -/
private theorem exists_conj_of_coefficients_eq' {γ g : GeneralLinear n F}
    (hγ : IsRegularSemisimple γ) (hg : coefficients g = coefficients γ) :
    ∃ x : GeneralLinear n F, x⁻¹ * γ * x = g := by
  have hpoly := Distribution.charpoly_eq_of_coeff_eq
    (g : Matrix (Fin n) (Fin n) F) (γ : Matrix (Fin n) (Fin n) F) (congrFun hg)
  obtain ⟨y, hy⟩ := exists_matrix_conj_of_charpoly_eq_of_separable _ _ hγ hpoly
  refine ⟨y⁻¹, ?_⟩
  simpa only [inv_inv] using (Units.ext hy : y * γ * y⁻¹ = g)

/-- An element of `GL_n(E)` whose norm has the characteristic coefficients of the norm of a
σ-regular `δ` is σ-conjugate to `δ`. -/
private theorem exists_twistedConj_of_norm_coefficients_eq'
    (hσ : IsCyclicAlgebra σ l) {δ g : GeneralLinear n E}
    (hδ : IsSigmaRegular σ l δ) (hg : coefficients (cyclicNorm σ l g) =
      coefficients (cyclicNorm σ l δ)) :
    ∃ x : GeneralLinear n E, x⁻¹ * δ * entrywiseAut σ n x = g := by
  obtain ⟨γ, hδγ, hγ⟩ := hδ
  obtain ⟨γ', hgγ'⟩ := (cyclicNormLemma F E σ l n hσ).1 g
  have hcoeff : coefficients (baseChange F E n γ') = coefficients (baseChange F E n γ) := by
    rw [← coefficients_associated hgγ', ← coefficients_associated hδγ, hg]
  have hpoly := charpoly_eq_of_baseChange_coefficients hσ hcoeff
  have hc : coefficients γ' = coefficients γ :=
    funext fun i => congrArg (fun p : Polynomial F => p.coeff i.val) hpoly
  obtain ⟨b, hb⟩ := exists_conj_of_coefficients_eq' hγ hc
  obtain ⟨x, hx⟩ := hδγ
  obtain ⟨y, hy⟩ := hgγ'
  refine (cyclicNormLemma F E σ l n hσ).2.2 δ g ⟨x * baseChange F E n b * y⁻¹, ?_⟩
  calc
    _ = y * ((baseChange F E n b)⁻¹ * (x⁻¹ * cyclicNorm σ l δ * x) *
        baseChange F E n b) * y⁻¹ := by group
    _ = y * baseChange F E n γ' * y⁻¹ := by
      rw [hx, ← map_inv, ← map_mul, ← map_mul, hb]
    _ = cyclicNorm σ l g := by rw [← hy]; group

end Fibers

section LocalConstancy

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E] {σ : E ≃ₐ[F] E} {l n : ℕ}

/-- For a cyclic algebra `E` over a nonarchimedean local field `F` and the measures `mE` of a
regular orbital profile on the σ-regular set of `GL_n(E)`, the normalized σ-orbital integral
`δ ↦ Λ_σ(φ, δ)` of every Schwartz–Bruhat function `φ`, not necessarily supported in the
σ-regular set, is locally constant on the σ-regular set. -/
theorem isLocallyConstant_sigmaOrbitalIntegral_of_profileData (hσ : IsCyclicAlgebra σ l)
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    {μE : Measure (GeneralLinear n E)}
    {mE : RegularOrbitalMeasures (entrywiseAut σ n).toMonoidHom μE {δ | IsSigmaRegular σ l δ}}
    {pE : {δ : GeneralLinear n E // IsSigmaRegular σ l δ} → Fin n → F}
    (dE : RegularOrbitalProfileData mE pE) (φ : SchwartzBruhat (GeneralLinear n E)) :
    IsLocallyConstant (fun r : {δ : GeneralLinear n E // IsSigmaRegular σ l δ} =>
      sigmaOrbitalIntegral σ n (r : GeneralLinear n E) (mE.quotient r) φ) := by
  let : Module.Finite F E := hσ.1
  let : T2Space F := LocalFieldTopology.t2Space F
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  let : T2Space E := (finiteAlgebraCoordinates (F := F) (E := E)).symm.t2Space
  have hE : IsLocallyProfinite (GeneralLinear n E) :=
    generalLinear_isLocallyProfinite_of_finiteAlgebra (F := F) n
  exact isLocallyConstant_twistedOrbitalIntegral_of_invariantCutoff dE hE
    (coefficients ∘ cyclicNorm σ l) (continuous_coefficients.comp (continuous_cyclicNorm σ l))
    (coefficients_cyclicNorm_conj hσ.pow_eq_one)
    (fun r g hg => exists_twistedConj_of_norm_coefficients_eq' hσ r.property hg) φ

end LocalConstancy

/-- Local integrability of twisted characters implies that a nonzero twisted trace forces
nonzero σ-orbital integrals on a nonempty open set of σ-regular elements, at the same universe
parameters. -/
def TwistedTraceOrbitalNonvanishingReductionStatement : Prop :=
  TwistedCharacterLocalIntegrabilityStatement.{u, v, uW} →
    TwistedTraceOrbitalNonvanishingStatement.{u, v, uW}

/-- Proof of `TwistedTraceOrbitalNonvanishingReductionStatement`. With `Θ` the twisted character
function, `tr(τ(φ) ∘ A) = ∫ φ Θ`; if every σ-orbital integral of `φ` at a σ-regular element
vanished, so would those of `φ Θ` (they are `Θ(δ)` times those of `φ`), and then `∫ φ Θ = 0`.
So some σ-regular `δ₀` has a nonzero σ-orbital integral; nonvanishing does not depend on the
compatible measures, and the normalized σ-orbital integrals of a regular orbital profile are
locally constant on the open σ-regular set. -/
theorem twistedTraceOrbitalNonvanishingReduction :
    TwistedTraceOrbitalNonvanishingReductionStatement.{u, v, uW} := by
  intro hint F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  have : Module.Finite F E := hE.1
  have := generalLinear_t2Space_of_finite F E n
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_totallyDisconnectedSpace_of_finite F E n
  let _ : MeasurableSpace (GeneralLinear n E) := borel _
  have _ : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro W _ _ τ hτ hirr A μ _ φ hφ
  obtain ⟨Θ, hΘ, hloc⟩ := hint F E σ l n hE τ hτ hirr A
  have hA : ∀ g : GeneralLinear n E, A.toLinearMap ∘ₗ τ g =
      τ ((entrywiseAut σ n).toMonoidHom g) ∘ₗ A.toLinearMap :=
    fun g => A.comp_apply_eq g
  -- The character function is invariant under σ-conjugation at σ-regular elements.
  have hinv : ∀ δ : GeneralLinear n E, IsSigmaRegular σ l δ →
      ∀ x : GeneralLinear n E, Θ (x⁻¹ * δ * entrywiseAut σ n x) = Θ δ := by
    intro δ hδ x
    have hδ' : IsSigmaRegular σ l (x⁻¹ * δ * entrywiseAut σ n x) := by
      obtain ⟨γ, hδγ, hγ⟩ := hδ
      refine ⟨γ, ?_, hγ⟩
      simpa using hδγ.twistedConj hE.pow_eq_one x 1
    have h1 := (hΘ.hasTwistedCharacterValue (hloc δ hδ)).twistedConj hA x⁻¹
    have heq : x⁻¹ * δ * ((entrywiseAut σ n).toMonoidHom x⁻¹)⁻¹ =
        x⁻¹ * δ * entrywiseAut σ n x := by
      simp
    rw [heq] at h1
    exact (hΘ.hasTwistedCharacterValue (hloc _ hδ')).unique h1
  -- Step 1: some σ-regular element has a nonzero σ-orbital integral.
  obtain ⟨δ₀, hδ₀, μ₀, h₀haar, h₀right, ν₀, hc₀, hne₀⟩ :
      ∃ δ₀ : GeneralLinear n E, IsSigmaRegular σ l δ₀ ∧
        ∃ (μ₀ : Measure (sigmaCentralizer σ n δ₀)) (_ : μ₀.IsHaarMeasure)
          (_ : μ₀.IsMulRightInvariant) (ν₀ : Measure (LeftQuotient (sigmaCentralizer σ n δ₀))),
          IsCompatible (sigmaCentralizer σ n δ₀) μ μ₀ ν₀ ∧
            sigmaOrbitalIntegral σ n δ₀ ν₀ ⇑φ ≠ 0 := by
    by_contra hcon
    apply hφ
    have hint₁ : Integrable (fun g => φ g * Θ g) μ := by
      have h₁ := ((hΘ μ).1).integrable_smul_left_of_hasCompactSupport φ.continuous
        φ.hasCompactSupport
      simpa only [smul_eq_mul] using h₁
    rw [(hΘ μ).2 φ]
    refine integral_eq_zero_of_sigmaOrbitalIntegral_eq_zero hE μ hint₁ ?_
    intro δ hδ μδ hμδ hμδr νδ hc
    have hfun : twistedOrbitFunction (entrywiseAut σ n) δ (fun g => φ g * Θ g) =
        fun q => Θ δ * twistedOrbitFunction (entrywiseAut σ n) δ (⇑φ) q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        simp only [twistedOrbitFunction_mk]
        rw [hinv δ hδ x, mul_comm]
    rw [sigmaOrbitalIntegral, twistedOrbitalIntegral, hfun, integral_const_mul]
    have h₀ : sigmaOrbitalIntegral σ n δ νδ ⇑φ = 0 := by
      by_contra hne
      exact hcon ⟨δ, hδ, μδ, hμδ, hμδr, νδ, hc, hne⟩
    rw [sigmaOrbitalIntegral, twistedOrbitalIntegral] at h₀
    rw [h₀, mul_zero]
  -- Step 2: the normalized σ-orbital integrals of a regular orbital profile.
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  obtain ⟨mF, mE, pF, pE, dF, dE, -, -⟩ :=
    regularOrbitalProfileExistence F E σ l n hE (Measure.haar : Measure (GeneralLinear n F)) μ
  let : T2Space F := LocalFieldTopology.t2Space F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  have := generalLinear_secondCountable_of_finiteAlgebra (F := F) (E := E) n
  -- Nonvanishing does not depend on the compatible measures.
  have hiff : ∀ (r : {δ : GeneralLinear n E // IsSigmaRegular σ l δ})
      (μδ : Measure (sigmaCentralizer σ n (r : GeneralLinear n E))) [μδ.IsHaarMeasure]
      [μδ.IsMulRightInvariant] (νδ : Measure (LeftQuotient (sigmaCentralizer σ n r))),
      IsCompatible (sigmaCentralizer σ n r) μ μδ νδ →
      (sigmaOrbitalIntegral σ n r νδ ⇑φ ≠ 0 ↔
        sigmaOrbitalIntegral σ n r (mE.quotient r) ⇑φ ≠ 0) := by
    intro r μδ _ _ νδ hc
    have hC : IsClosed (sigmaCentralizer σ n r : Set (GeneralLinear n E)) :=
      isClosed_twistedCentralizer (entrywiseAut σ n) (continuous_entrywiseAut σ n) _
    let : LocallyCompactSpace (sigmaCentralizer σ n r) := hC.locallyCompactSpace
    let : SecondCountableTopology (sigmaCentralizer σ n r) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    -- Restate the profile measures over `sigmaCentralizer σ n r`, so that their instances and
    -- σ-algebras agree syntactically with those of `μδ` and `νδ`.
    let μr : Measure (sigmaCentralizer σ n r) := mE.centralizer r
    let νr : Measure (LeftQuotient (sigmaCentralizer σ n r)) := mE.quotient r
    have : μr.IsHaarMeasure := mE.haar r
    have : μr.IsMulRightInvariant := mE.rightInvariant r
    have hc' : IsCompatible (sigmaCentralizer σ n r) μ μr νr := mE.compatible r
    -- The two centralizer measures differ by a positive scalar, hence so do the quotients.
    obtain ⟨c, hc0, hcμ⟩ := exists_eq_smul_of_isMulRightInvariant μδ μr
    have hν : c • νr = (1 : NNReal) • νδ :=
      hc.smul_eq_smul hC hc' (one_smul _ _).symm hcμ
    rw [one_smul] at hν
    change sigmaOrbitalIntegral σ n r νδ ⇑φ ≠ 0 ↔ sigmaOrbitalIntegral σ n r νr ⇑φ ≠ 0
    rw [← hν, sigmaOrbitalIntegral, sigmaOrbitalIntegral,
      twistedOrbitalIntegral_smul_measure]
    constructor
    · intro hne h0
      exact hne (by rw [h0, smul_zero])
    · intro hne h0
      rcases smul_eq_zero.mp h0 with h1 | h1
      · exact hc0 (by exact_mod_cast h1)
      · exact hne h1
  let r₀ : {δ : GeneralLinear n E // IsSigmaRegular σ l δ} := ⟨δ₀, hδ₀⟩
  have hne₀' : sigmaOrbitalIntegral σ n δ₀ (mE.quotient r₀) ⇑φ ≠ 0 :=
    (hiff r₀ μ₀ ν₀ hc₀).mp hne₀
  obtain ⟨V, hVo, hr₀V, hV⟩ :=
    (isLocallyConstant_sigmaOrbitalIntegral_of_profileData hE dE φ).exists_open r₀
  refine ⟨Subtype.val '' V, dE.isOpen.isOpenMap_subtype_val V hVo, ⟨δ₀, r₀, hr₀V, rfl⟩, ?_⟩
  rintro _ ⟨r, hrV, rfl⟩
  refine ⟨r.property, ?_⟩
  intro μδ _ _ νδ hc
  rw [hiff r μδ νδ hc]
  rw [hV r hrV]
  exact hne₀'

end Langlands.BaseChange
