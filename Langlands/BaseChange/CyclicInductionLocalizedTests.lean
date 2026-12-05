import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.CyclicInductionTorusTransport
import Langlands.BaseChange.CyclicInductionRegularConjugacy
import Langlands.BaseChange.CyclicInductionTransferCovariance
import Langlands.BaseChange.OrdinaryConjugationBoxChoice
import Langlands.BaseChange.OrdinaryRegularProfileRestriction
import Langlands.BaseChange.WeightedRegularOrbitalCharts
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.BaseChange.RegularOrbitalNormalization
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight

/-! # Localized matching tests at a regular elliptic restriction of scalars -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.QuotientIntegration
  Langlands.TraceFormula
open scoped NNReal ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

section Generic

/-- The indicator of a compact open set in a Hausdorff space, as a Schwartz–Bruhat
function. -/
private def indicatorTest {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X}
    (hSo : IsOpen S) (hSc : IsCompact S) (c : ℂ) : SchwartzBruhat X :=
  ⟨S.indicator fun _ => c, by
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, ?_⟩
    · by_cases hx : x ∈ S
      · filter_upwards [hSo.mem_nhds hx] with y hy
        rw [indicator_of_mem hy, indicator_of_mem hx]
      · filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds hx] with y hy
        rw [indicator_of_notMem hy, indicator_of_notMem hx]
    · exact HasCompactSupport.of_support_subset_isCompact hSc support_indicator_subset⟩

private theorem indicatorTest_apply {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X}
    (hSo : IsOpen S) (hSc : IsCompact S) (c : ℂ) (x : X) :
    indicatorTest hSo hSc c x = S.indicator (fun _ => c) x := rfl

/-- In a closed subgroup of `GL_n(L)`, every open neighbourhood of a point contains a
compact open neighbourhood of it. -/
private theorem exists_isCompact_isOpen_subset {L : Type u} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {n : ℕ}
    (S : Subgroup (GeneralLinear n L)) (hS : IsClosed (S : Set (GeneralLinear n L)))
    (t₀ : S) {O : Set S} (hO : IsOpen O) (ht₀ : t₀ ∈ O) :
    ∃ B : Set S, IsCompact B ∧ IsOpen B ∧ t₀ ∈ B ∧ B ⊆ O := by
  obtain ⟨O', hO'o, hO'⟩ := isOpen_induced_iff.mp hO
  let N : Set (GeneralLinear n L) := {g | (t₀ : GeneralLinear n L) * g ∈ O'}
  have ht₀' : (t₀ : GeneralLinear n L) ∈ O' := by
    have h : t₀ ∈ Subtype.val ⁻¹' O' := hO'.symm ▸ ht₀
    exact h
  have hN : N ∈ 𝓝 (1 : GeneralLinear n L) := by
    apply (hO'o.preimage (continuous_const.mul continuous_id)).mem_nhds
    change (t₀ : GeneralLinear n L) * 1 ∈ O'
    rwa [mul_one]
  obtain ⟨K₀, hK₀c, hK₀N⟩ := LocalFieldTopology.generalLinear_compactOpen L n N hN
  let B : Set S := {s | (t₀ : GeneralLinear n L)⁻¹ * s ∈ K₀}
  have hB : B = Subtype.val ⁻¹'
      ((fun g => (t₀ : GeneralLinear n L) * g) '' (K₀ : Set (GeneralLinear n L))) := by
    ext s
    constructor
    · intro h
      exact ⟨_, h, mul_inv_cancel_left _ _⟩
    · rintro ⟨g, hg, hgs⟩
      change (t₀ : GeneralLinear n L)⁻¹ * s ∈ K₀
      rw [← hgs, inv_mul_cancel_left]
      exact hg
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rw [hB]
    exact hS.isClosedEmbedding_subtypeVal.isCompact_preimage
      (hK₀c.image (continuous_const.mul continuous_id))
  · exact K₀.isOpen.preimage (continuous_const.mul continuous_subtype_val)
  · change (t₀ : GeneralLinear n L)⁻¹ * t₀ ∈ K₀
    rw [inv_mul_cancel]
    exact K₀.one_mem
  · intro s hs
    have h := hK₀N hs
    change (t₀ : GeneralLinear n L) * ((t₀ : GeneralLinear n L)⁻¹ * s) ∈ O' at h
    rw [mul_inv_cancel_left] at h
    rw [← hO']
    exact h

/-- A compact open subgroup has positive finite mass relative to a Haar measure of a closed
subgroup. -/
private theorem massRatio_toReal_ne_zero {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] (S : Subgroup X)
    (hS : IsClosed (S : Set X)) (τ : Measure S) [τ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts τ] (K : OpenSubgroup X) (hK : IsCompact (K : Set X)) :
    (μ (K : Set X) / τ {h : S | (h : X) ∈ K}).toReal ≠ 0 := by
  have h1 : μ (K : Set X) ≠ 0 := K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩
  have h2 : μ (K : Set X) ≠ ∞ := hK.measure_lt_top.ne
  have hpre : IsCompact {h : S | (h : X) ∈ K} :=
    hS.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have h3 : τ {h : S | (h : X) ∈ K} ≠ ∞ := hpre.measure_lt_top.ne
  have h4 : τ {h : S | (h : X) ∈ K} ≠ 0 :=
    (K.isOpen.preimage continuous_subtype_val).measure_ne_zero τ ⟨1, K.one_mem⟩
  exact ENNReal.toReal_ne_zero.mpr
    ⟨(ENNReal.div_pos_iff.mpr ⟨h1, h3⟩).ne', ENNReal.div_ne_top h2 h4⟩

end Generic

section Matching

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E]
  [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
variable {d m : ℕ} (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) {σ : E ≃ₐ[F] E} (e₀ : E)
variable [T2Space (GeneralLinear (m * d) F)] [LocallyCompactSpace (GeneralLinear (m * d) F)]
  [SecondCountableTopology (GeneralLinear (m * d) F)]
variable [T2Space (GeneralLinear m E)] [LocallyCompactSpace (GeneralLinear m E)]
  [SecondCountableTopology (GeneralLinear m E)]
variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
variable {μG : Measure (GeneralLinear (m * d) F)} {μH : Measure (GeneralLinear m E)}

/-- Matching at the points of the regular restriction locus with the normalized measure
families implies matching for all admissible centralizer measures. -/
private theorem normalizedKappaMatching
    {MG : RegularOrbitalMeasures (MonoidHom.id (GeneralLinear (m * d) F)) μG
      {r | IsRegularSemisimple r}}
    {MH : RegularOrbitalMeasures (MonoidHom.id (GeneralLinear m E)) μH
      (regularRestrictionLocus (m := m) b)}
    (hMG : MG.IsNormalized) (hMH : MH.IsNormalized)
    (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ)
    (h : ∀ γ : regularRestrictionLocus (m := m) b,
      inductionTransferFactor b κ σ e₀ γ.val *
          normalizedWeightedIntegral MG (κ.comp GeneralLinear.determinant) φ
            ⟨restrictionEmbedding b m γ.val, γ.property⟩ =
        orbitalIntegral γ.val (MH.quotient γ) f) :
    AreKappaMatching b κ σ e₀ μG μH φ f := by
  intro g hg
  let γ : regularRestrictionLocus (m := m) b := ⟨g, hg⟩
  let r : {r : GeneralLinear (m * d) F | IsRegularSemisimple r} :=
    ⟨restrictionEmbedding b m g, hg⟩
  let τH : Measure (glCentralizer g) := MH.centralizer γ
  let τG : Measure (glCentralizer (restrictionEmbedding b m g)) := MG.centralizer r
  let : τH.IsHaarMeasure := MH.haar γ
  let : τH.IsMulRightInvariant := MH.rightInvariant γ
  let : τG.IsHaarMeasure := MG.haar r
  let : τG.IsMulRightInvariant := MG.rightInvariant r
  obtain ⟨kH, hkH⟩ := hMH γ
  obtain ⟨kG, hkG⟩ := hMG r
  have hmap : Measure.map (fun t : glCentralizer g => restrictionEmbedding b m t.val) τH =
      Measure.map (fun t : glCentralizer (restrictionEmbedding b m g) => t.val) τG := by
    change Measure.map _ (MH.centralizer γ) = Measure.map _ (MG.centralizer r)
    rw [hkH, hkG]
    exact map_restrictionCentralizer_haar b g hg kH kG
  exact KappaMatchAt.of_compatible b (τH := τH) (τG := τG)
    (MH.compatible γ) (MG.compatible r) hmap (h γ)

end Matching

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E] {m d : ℕ}
  (b : Module.Basis (Fin d) F E) {σ : E ≃ₐ[F] E} (κ : Fˣ →* Circle)

local notation "ι" => restrictionEmbedding b m
local notation "C" => cyclicInductionGaloisConjugator b m σ

/-- **Localized matching tests.** Let `γ ∈ GL_m(E)` have regular elliptic image in
`GL_{md}(F)`. For all Haar measures and all open neighbourhoods `U` of the image of `γ` and
`U' i` of its Galois conjugates `σ^i γ`, there are a test `φ` supported in `U` and tests
`f i` supported in `U' i`, all supported in the regular set, such that `φ` and `∑ i, f i`
have matching `κ`-orbital integrals, the integral of `φ` is a nonzero number `a`, and each
`f i` has integral `a / Δ(γ)*`. The tests are constant on conjugation boxes `Ad(K)(B)`. -/
theorem exists_localizedKappaMatchingTests (hσ : IsCyclicAlgebra σ d)
    (hκ : κ.ker = LocalClassField.normSubgroup F E) {e₀ : E} (he : e₀ ≠ 0)
    (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) {γ : GeneralLinear m E}
    (hγ : IsRegularElliptic (ι γ))
    [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)] :
    ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
      (U : Set (GeneralLinear (m * d) F)) (U' : Fin d → Set (GeneralLinear m E)),
      IsOpen U → ι γ ∈ U → (∀ i, IsOpen (U' i)) →
      (∀ i, entrywiseAut (σ ^ (i : ℕ)) m γ ∈ U' i) →
      ∃ (φ : SchwartzBruhat (GeneralLinear (m * d) F))
        (f : Fin d → SchwartzBruhat (GeneralLinear m E)) (a : ℂ),
        IsRegularSupported φ ∧
        (∀ h : GeneralLinear m E, (∑ i, f i : SchwartzBruhat (GeneralLinear m E)) h ≠ 0 →
          IsRegularSemisimple (ι h)) ∧
        AreKappaMatching b κ σ e₀ μG μH φ (∑ i, f i : SchwartzBruhat (GeneralLinear m E)) ∧
        Function.support (φ : GeneralLinear (m * d) F → ℂ) ⊆ U ∧
        (∀ i, Function.support (f i : GeneralLinear m E → ℂ) ⊆ U' i) ∧
        a ≠ 0 ∧ (∫ x, φ x ∂μG) = a ∧
        ∀ i, (∫ x, f i x ∂μH) * star (inductionTransferFactor b κ σ e₀ γ) = a := by
  classical
  intro μG _ μH _ U U' hUo hUγ hU'o hU'γ
  -- Topological and measure-theoretic instances.
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space E := LocalFieldTopology.t2Space E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let : T2Space (GeneralLinear (m * d) F) := LocalFieldTopology.generalLinear_t2Space F _
  let : LocallyCompactSpace (GeneralLinear (m * d) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : SecondCountableTopology (GeneralLinear (m * d) F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F _
  let : T2Space (GeneralLinear m E) := LocalFieldTopology.generalLinear_t2Space E _
  let : LocallyCompactSpace (GeneralLinear m E) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace E _
  let : SecondCountableTopology (GeneralLinear m E) :=
    LocalFieldTopology.generalLinear_secondCountableTopology E _
  let : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  let : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μH
  let : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant F (m * d) μG
  let : μH.IsMulRightInvariant := generalLinear_haar_rightInvariant E m μH
  -- The determinant character and the transfer factor at `γ`.
  let ω : GeneralLinear (m * d) F →* Circle := κ.comp GeneralLinear.determinant
  let δ := inductionTransferFactor b κ σ e₀ γ
  have hω : IsLocallyConstant fun x => (ω x : ℂ) :=
    (locallyConstant_cyclicInductionCharacter κ hκ).comp_continuous
      Matrix.GeneralLinearGroup.continuous_det
  have hωι (x : GeneralLinear m E) : ω (ι x) = 1 := by
    change κ (GeneralLinear.determinant (ι x)) = 1
    rw [← MonoidHom.mem_ker, hκ, determinant_restrictionEmbedding]
    exact ⟨GeneralLinear.determinant x, rfl⟩
  have hreg : IsRegularSemisimple (ι γ) := hγ.1
  have hconjreg (y z : GeneralLinear (m * d) F) (hz : IsRegularSemisimple z) :
      IsRegularSemisimple (y⁻¹ * z * y) := (isRegularSemisimple_conj_iff y z).mpr hz
  have hconjreg' (y z : GeneralLinear (m * d) F) (hz : IsRegularSemisimple z) :
      IsRegularSemisimple (y * z * y⁻¹) := by
    simpa only [inv_inv] using hconjreg y⁻¹ z hz
  have hregH {x : GeneralLinear m E} (hx : IsRegularSemisimple (ι x)) : IsRegularSemisimple x :=
    isRegularSemisimple_of_restrictionEmbedding hσ b hx
  -- The Galois powers of `γ`.
  let γi : Fin d → GeneralLinear m E := fun i => entrywiseAut (σ ^ (i : ℕ)) m γ
  have hregi (i : Fin d) : IsRegularSemisimple (ι (γi i)) := by
    change IsRegularSemisimple (ι (entrywiseAut (σ ^ (i : ℕ)) m γ))
    rw [restrictionEmbedding_entrywiseAut_pow_eq_conj]
    exact hconjreg' _ _ hreg
  -- Normalized measure families on the two regular loci.
  obtain ⟨MG, hMG, -⟩ := exists_normalizedOrdinaryProfiles F (m * d) μG
  obtain ⟨N, hN, -⟩ := exists_normalizedOrdinaryProfiles E m μH
  have hSR : regularRestrictionLocus (m := m) b ⊆ {r : GeneralLinear m E | IsRegularSemisimple r} :=
    fun _ h => hregH h
  let MH := N.restrict hSR
  have hMH : MH.IsNormalized := hN.restrict hSR
  -- The base torus.
  have hselfG : ι γ ∈ glCentralizer (ι γ) := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply]
    group
  let TG : WeylTorus F (m * d) := ⟨glCentralizer (ι γ), ι γ, hreg, rfl⟩
  let tG : TG.regularPoints := ⟨⟨ι γ, hselfG⟩, hreg⟩
  have kG := regularCentralizer_hasLargestCompactOpenSubgroup F (m * d) (ι γ) hreg
  have hclosedG := isClosed_twistedCentralizer (MonoidHom.id (GeneralLinear (m * d) F))
    continuous_id (ι γ)
  let : LocallyCompactSpace (glCentralizer (ι γ)) := hclosedG.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer (ι γ)) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have hrightG : kG.haar.IsMulRightInvariant := by
    refine ⟨fun t => ?_⟩
    have heq : (· * t) = (t * ·) := funext fun s => glCentralizer_mul_comm hreg s t
    rw [heq, MeasureTheory.map_mul_left_eq_self]
  obtain ⟨νG, hνG⟩ := compatibleMeasureExists (glCentralizer (ι γ)) hclosedG μG kG.haar
  -- The tori at the Galois powers.
  have hselfH (i : Fin d) : γi i ∈ glCentralizer (γi i) := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply]
    group
  let TH (i : Fin d) : WeylTorus E m := ⟨glCentralizer (γi i), γi i, hregH (hregi i), rfl⟩
  let tH (i : Fin d) : (TH i).regularPoints := ⟨⟨γi i, hselfH i⟩, hregH (hregi i)⟩
  have kH (i : Fin d) :=
    regularCentralizer_hasLargestCompactOpenSubgroup E m (γi i) (hregH (hregi i))
  have hclosedH (i : Fin d) := isClosed_twistedCentralizer (MonoidHom.id (GeneralLinear m E))
    continuous_id (γi i)
  have hrightH : ∀ i, (kH i).haar.IsMulRightInvariant := fun i => by
    refine ⟨fun t => ?_⟩
    have heq : (· * t) = (t * ·) := funext fun s => glCentralizer_mul_comm (hregH (hregi i)) s t
    rw [heq, MeasureTheory.map_mul_left_eq_self]
  have hνH' (i : Fin d) : CompatibleMeasureExists (glCentralizer (γi i)) μH (kH i).haar :=
    compatibleMeasureExists (glCentralizer (γi i)) (hclosedH i) μH (kH i).haar
  let νH (i : Fin d) := (hνH' i).choose
  have hνH (i : Fin d) : IsCompatible (glCentralizer (γi i)) μH (kH i).haar (νH i) :=
    (hνH' i).choose_spec
  -- Box neighbourhoods in both groups.
  obtain ⟨KG, WG, hKGc, hKGω, hWGo, htWG, hWGsep, -, hWGU, hWGbox⟩ :=
    TG.exists_conjugationBox_neighbourhood tG μG kG.haar νG hνG ω hω hUo hUγ
  have hone : IsLocallyConstant fun x : GeneralLinear m E =>
      ((1 : GeneralLinear m E →* Circle) x : ℂ) := by
    exact IsLocallyConstant.of_constant _ fun _ _ => rfl
  choose KH WH hKHc hKH1 hWHo htWH hWHsep hWHwt hWHU hWHbox using fun i : Fin d =>
    (TH i).exists_conjugationBox_neighbourhood (tH i) μH (kH i).haar (νH i) (hνH i) 1 hone
      (hU'o i) (hU'γ i)
  -- The Galois transport of tori.
  let e (i : Fin d) : glCentralizer (γi i) ≃ₜ* glCentralizer (ι γ) :=
    galoisTorusEquiv b σ γ i (hregi i)
  have hRegOpenG : IsOpen (TG.regularPoints : Set (glCentralizer (ι γ))) :=
    (isOpen_regularSemisimple (m * d)).preimage continuous_subtype_val
  have hRegOpenH (i : Fin d) : IsOpen ((TH i).regularPoints : Set (glCentralizer (γi i))) :=
    (isOpen_regularSemisimple m).preimage continuous_subtype_val
  -- The restriction preimage on the base centralizer.
  let ρ : glCentralizer (ι γ) → GeneralLinear m E := fun t =>
    ((restrictionCentralizerEquiv b γ hreg).symm t).val
  have hρ (t : glCentralizer (ι γ)) : ι (ρ t) = t.val :=
    congrArg Subtype.val ((restrictionCentralizerEquiv b γ hreg).apply_symm_apply t)
  have hρc : Continuous ρ :=
    continuous_subtype_val.comp (restrictionCentralizerEquiv b γ hreg).symm.continuous
  let P : TG.regularPoints → regularRestrictionLocus (m := m) b := fun t => ⟨ρ t.val, by
    change IsRegularSemisimple (ι (ρ t.val))
    rw [hρ]
    exact t.property⟩
  have hPc : Continuous P := (hρc.comp continuous_subtype_val).subtype_mk _
  have hΔloc := (locallyConstant_inductionTransferFactor hσ b κ hκ he hfix).comp_continuous hPc
  -- The open set of admissible torus points.
  let O3 : Set TG.regularPoints := {t | inductionTransferFactor b κ σ e₀ (ρ t.val) = δ}
  have hO3 : IsOpen O3 := hΔloc.isOpen_fiber δ
  let O1 : Set (glCentralizer (ι γ)) := Subtype.val '' WG
  have hO1 : IsOpen O1 := hRegOpenG.isOpenMap_subtype_val _ hWGo
  let O2 (i : Fin d) : Set (glCentralizer (ι γ)) := e i '' (Subtype.val '' WH i)
  have hO2 (i : Fin d) : IsOpen (O2 i) :=
    (e i).toHomeomorph.isOpenMap _ ((hRegOpenH i).isOpenMap_subtype_val _ (hWHo i))
  let O3' : Set (glCentralizer (ι γ)) := Subtype.val '' O3
  have hO3' : IsOpen O3' := hRegOpenG.isOpenMap_subtype_val _ hO3
  let O4 : Set (glCentralizer (ι γ)) := {t | IsRegularElliptic t.val}
  have hO4 : IsOpen O4 := (isOpen_regularElliptic F (m * d)).preimage continuous_subtype_val
  let O := O1 ∩ (⋂ i, O2 i) ∩ O3' ∩ O4
  have hO : IsOpen O := ((hO1.inter (isOpen_iInter_of_finite hO2)).inter hO3').inter hO4
  have he_tH (i : Fin d) : e i ⟨γi i, hselfH i⟩ = ⟨ι γ, hselfG⟩ := by
    apply Subtype.ext
    rw [galoisTorusEquiv_apply_coe]
    exact conj_restrictionEmbedding_entrywiseAut_pow b σ i γ
  have hργ : ρ ⟨ι γ, hselfG⟩ = γ := restrictionEmbedding_injective' b (hρ _)
  have htO : (⟨ι γ, hselfG⟩ : glCentralizer (ι γ)) ∈ O := by
    refine ⟨⟨⟨⟨tG, htWG, rfl⟩, mem_iInter.mpr fun i =>
      ⟨⟨γi i, hselfH i⟩, ⟨tH i, htWH i, rfl⟩, he_tH i⟩⟩, ⟨tG, ?_, rfl⟩⟩, hγ⟩
    change inductionTransferFactor b κ σ e₀ (ρ ⟨ι γ, hselfG⟩) = δ
    rw [hργ]
  -- A compact open class-separating torus set.
  obtain ⟨B, hBc, hBo, htB, hBO⟩ :=
    exists_isCompact_isOpen_subset (glCentralizer (ι γ)) hclosedG ⟨ι γ, hselfG⟩ hO htO
  have hBreg (t : glCentralizer (ι γ)) (ht : t ∈ B) : IsRegularSemisimple t.val := by
    obtain ⟨w, -, hw⟩ := (hBO ht).1.1.1
    rw [← hw]
    exact w.property
  have hBell (t : glCentralizer (ι γ)) (ht : t ∈ B) : IsRegularElliptic t.val := (hBO ht).2
  have hBΔ (t : glCentralizer (ι γ)) (ht : t ∈ B) :
      inductionTransferFactor b κ σ e₀ (ρ t) = δ := by
    obtain ⟨w, hw, hwt⟩ := (hBO ht).1.2
    rw [← hwt]
    exact hw
  have hreg_of_e (i : Fin d) (x : glCentralizer (γi i)) (hx : e i x ∈ B) :
      IsRegularSemisimple x.val := by
    apply hregH
    rw [restrictionEmbedding_eq_galoisTorusEquiv b σ γ i (hregi i) x]
    exact hconjreg' _ _ (hBreg _ hx)
  let BG : Set TG.regularPoints := Subtype.val ⁻¹' B
  let BH (i : Fin d) : Set (TH i).regularPoints := (fun s => e i s.val) ⁻¹' B
  have hBGW : BG ⊆ WG := by
    intro t ht
    obtain ⟨w, hw, hwt⟩ := (hBO ht).1.1.1
    rwa [Subtype.val_injective hwt] at hw
  have hBHW (i : Fin d) : BH i ⊆ WH i := by
    intro s hs
    obtain ⟨_, ⟨w, hw, rfl⟩, hwe⟩ := mem_iInter.mp (hBO hs).1.1.2 i
    have hws : w = s := Subtype.val_injective ((e i).injective hwe)
    rwa [hws] at hw
  have hBGo : IsOpen BG := hBo.preimage continuous_subtype_val
  have hBHo (i : Fin d) : IsOpen (BH i) :=
    hBo.preimage ((e i).continuous.comp continuous_subtype_val)
  -- The class-separating sets in the two groups.
  let SG : Set (GeneralLinear (m * d) F) := (fun t : TG.regularPoints => t.val.val) '' BG
  let SH (i : Fin d) : Set (GeneralLinear m E) :=
    (fun s : (TH i).regularPoints => s.val.val) '' BH i
  have hSG_eq : SG = Subtype.val '' B := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.val, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, hBreg t ht⟩, ht, rfl⟩
  have hSH_eq (i : Fin d) : SH i = Subtype.val '' ((e i) ⁻¹' B) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.val, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hreg_of_e i s hs⟩, hs, rfl⟩
  have hSGc : IsCompact SG := by
    rw [hSG_eq]
    exact hBc.image continuous_subtype_val
  have hSHc (i : Fin d) : IsCompact (SH i) := by
    rw [hSH_eq]
    exact ((e i).toHomeomorph.isCompact_preimage.mpr hBc).image continuous_subtype_val
  have hsepG : ∀ x ∈ SG, ∀ y ∈ SG, IsConj x y → x = y := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    rw [hWGsep s (hBGW hs) t (hBGW ht) hst]
  have hsepH (i : Fin d) : ∀ x ∈ SH i, ∀ y ∈ SH i, IsConj x y → x = y := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    rw [hWHsep i s (hBHW i hs) t (hBHW i ht) hst]
  have hmemSG {r : GeneralLinear (m * d) F} (hr : r ∈ SG) :
      ∃ hr' : r ∈ glCentralizer (ι γ), (⟨r, hr'⟩ : glCentralizer (ι γ)) ∈ B := by
    obtain ⟨t, ht, rfl⟩ := hr
    exact ⟨t.val.property, ht⟩
  have hcentG {r : GeneralLinear (m * d) F} (hr : r ∈ SG) :
      glCentralizer r = glCentralizer (ι γ) := by
    obtain ⟨t, -, rfl⟩ := hr
    exact TG.glCentralizer_eq_of_regularPoint t
  have hcentH (i : Fin d) {s : GeneralLinear m E} (hs : s ∈ SH i) :
      glCentralizer s = glCentralizer (γi i) := by
    obtain ⟨t, -, rfl⟩ := hs
    exact (TH i).glCentralizer_eq_of_regularPoint t
  -- The boxes and the tests.
  let boxG := conjugationBox KG.toSubgroup SG
  let boxH (i : Fin d) := conjugationBox (KH i).toSubgroup (SH i)
  have hboxGo : IsOpen boxG := (hWGbox BG hBGW hBGo).1
  have hboxGm : μG boxG = (TG.discriminantWeight tG : ℝ≥0∞) *
      (μG (KG : Set (GeneralLinear (m * d) F)) /
        kG.haar {h | (h : GeneralLinear (m * d) F) ∈ KG} * kG.haar.comap Subtype.val BG) :=
    (hWGbox BG hBGW hBGo).2
  have hboxHo (i : Fin d) : IsOpen (boxH i) := (hWHbox i (BH i) (hBHW i) (hBHo i)).1
  have hboxHm (i : Fin d) : μH (boxH i) = ((TH i).discriminantWeight (tH i) : ℝ≥0∞) *
      (μH (KH i : Set (GeneralLinear m E)) /
        (kH i).haar {h | (h : GeneralLinear m E) ∈ KH i} *
          (kH i).haar.comap Subtype.val (BH i)) :=
    (hWHbox i (BH i) (hBHW i) (hBHo i)).2
  have hboxGc : IsCompact boxG := isCompact_conjugationBox hKGc hSGc
  have hboxHc (i : Fin d) : IsCompact (boxH i) := isCompact_conjugationBox (hKHc i) (hSHc i)
  let mG : ℝ := (μG (KG : Set (GeneralLinear (m * d) F)) /
    kG.haar {h | (h : GeneralLinear (m * d) F) ∈ KG}).toReal
  let mH (i : Fin d) : ℝ := (μH (KH i : Set (GeneralLinear m E)) /
    (kH i).haar {h | (h : GeneralLinear m E) ∈ KH i}).toReal
  have hmH (i : Fin d) : mH i ≠ 0 :=
    massRatio_toReal_ne_zero μH _ (hclosedH i) (kH i).haar (KH i) (hKHc i)
  let c (i : Fin d) : ℂ := δ * mG / mH i
  let φ : SchwartzBruhat (GeneralLinear (m * d) F) := indicatorTest hboxGo hboxGc 1
  let f (i : Fin d) : SchwartzBruhat (GeneralLinear m E) :=
    indicatorTest (hboxHo i) (hboxHc i) (c i)
  have hφ_eq : (φ : GeneralLinear (m * d) F → ℂ) = boxG.indicator fun _ => 1 := rfl
  have hf_eq (i : Fin d) : (f i : GeneralLinear m E → ℂ) = (boxH i).indicator fun _ => c i := rfl
  have hsum (h : GeneralLinear m E) :
      (∑ i, f i : SchwartzBruhat (GeneralLinear m E)) h = ∑ i, f i h := by
    show (Subtype.val (∑ i, f i)) h = ∑ i, (f i).val h
    rw [Submodule.coe_sum, Finset.sum_apply]
  -- Matching.
  have hmatch : AreKappaMatching b κ σ e₀ μG μH φ
      (∑ i, f i : SchwartzBruhat (GeneralLinear m E)) := by
    apply normalizedKappaMatching b κ e₀ hMG hMH
    intro γ'
    show inductionTransferFactor b κ σ e₀ γ'.val *
        normalizedWeightedIntegral MG ω (φ : GeneralLinear (m * d) F → ℂ)
          ⟨ι γ'.val, γ'.property⟩ =
      orbitalIntegral γ'.val (MH.quotient γ')
        ((∑ j, f j : SchwartzBruhat (GeneralLinear m E)) : GeneralLinear m E → ℂ)
    by_cases hB : ∃ r ∈ SG, IsConj r (ι γ'.val)
    · obtain ⟨r, hr, hrconj⟩ := hB
      obtain ⟨hr', hrB⟩ := hmemSG hr
      obtain ⟨⟨tH', htH'⟩, hrt⟩ := (restrictionCentralizerMulEquiv b γ hreg).surjective ⟨r, hr'⟩
      have hrt' : ι tH' = r := congrArg Subtype.val hrt
      subst hrt'
      have hregt : IsRegularSemisimple (ι tH') := hBreg ⟨ι tH', hr'⟩ hrB
      have hellt : IsRegularElliptic (ι tH') := hBell ⟨ι tH', hr'⟩ hrB
      have hΔt : inductionTransferFactor b κ σ e₀ tH' = δ := by
        have h := hBΔ ⟨ι tH', hr'⟩ hrB
        have hρt : ρ ⟨ι tH', hr'⟩ = tH' := restrictionEmbedding_injective' b (hρ _)
        rwa [hρt] at h
      obtain ⟨i, hi, huniq⟩ := (isConj_restrictionEmbedding_iff hσ b hellt).mp hrconj
      obtain ⟨c₀, hc₀⟩ := isConj_iff.mp hi
      set s := entrywiseAut (σ ^ (i : ℕ)) m tH' with hs_def
      have hγ' : γ'.val = c₀⁻¹⁻¹ * s * c₀⁻¹ := by
        rw [inv_inv]
        exact hc₀.symm
      have hsmem : s ∈ glCentralizer (γi i) := by
        have h := congrArg (entrywiseAut (σ ^ (i : ℕ)) m) ((mem_twistedCentralizer _ _ _).mp htH')
        rw [mem_twistedCentralizer]
        simpa only [MonoidHom.id_apply, map_mul, map_inv] using h
      have hιs : ι s = C ^ (i : ℕ) * ι tH' * (C ^ (i : ℕ))⁻¹ :=
        restrictionEmbedding_entrywiseAut_pow_eq_conj b σ i tH'
      have hes : e i ⟨s, hsmem⟩ = ⟨ι tH', hr'⟩ := by
        apply Subtype.ext
        rw [galoisTorusEquiv_apply_coe]
        exact conj_restrictionEmbedding_entrywiseAut_pow b σ i tH'
      have hregs : IsRegularSemisimple (ι s) := by
        rw [hιs]
        exact hconjreg' _ _ hregt
      have hsSH : s ∈ SH i := ⟨⟨⟨s, hsmem⟩, hregH hregs⟩, show e i ⟨s, hsmem⟩ ∈ B by
        rw [hes]
        exact hrB, rfl⟩
      -- The left side.
      have hΔγ' : inductionTransferFactor b κ σ e₀ γ'.val =
          (κ (GeneralLinear.determinant C) : ℂ) ^ (i : ℕ) * δ := by
        rw [hγ', inductionTransferFactor_conj, hs_def,
          inductionTransferFactor_entrywiseAut_pow_galoisConjugator b κ hσ he hfix hregt, hΔt]
      have hWconj : normalizedWeightedIntegral MG ω (φ : GeneralLinear (m * d) F → ℂ)
            ⟨ι γ'.val, γ'.property⟩ =
          (ω ((C ^ (i : ℕ))⁻¹ * ι c₀⁻¹) : ℂ)⁻¹ *
            normalizedWeightedIntegral MG ω (φ : GeneralLinear (m * d) F → ℂ)
              ⟨ι tH', hregt⟩ := by
        apply normalizedWeightedIntegral_eq_of_conj hMG ω
        · change ι γ'.val = ((C ^ (i : ℕ))⁻¹ * ι c₀⁻¹)⁻¹ * ι tH' * ((C ^ (i : ℕ))⁻¹ * ι c₀⁻¹)
          rw [hγ']
          simp only [map_mul, map_inv, hιs]
          group
        · exact kappa_eq_one_on_restrictionCentralizer b hκ tH' hregt
        · exact kappa_eq_one_on_restrictionCentralizer b hκ γ'.val γ'.property
      have hωy : (ω ((C ^ (i : ℕ))⁻¹ * ι c₀⁻¹) : ℂ)⁻¹ =
          (κ (GeneralLinear.determinant C) : ℂ) ^ (i : ℕ) := by
        rw [map_mul, hωι, mul_one, map_inv, map_pow, Circle.coe_inv, Circle.coe_pow, inv_inv]
        try rfl
      have hBoxW : normalizedWeightedIntegral MG ω (φ : GeneralLinear (m * d) F → ℂ)
          ⟨ι tH', hregt⟩ = (mG : ℂ) := by
        have hrω := kappa_eq_one_on_restrictionCentralizer b hκ tH' hregt
        rw [normalizedWeightedIntegral_of_trivial (M := MG) ω (φ : GeneralLinear (m * d) F → ℂ)
          ⟨ι tH', hregt⟩ hrω]
        obtain ⟨kr, hkr⟩ := hMG ⟨ι tH', hregt⟩
        let : (MG.centralizer ⟨ι tH', hregt⟩).IsHaarMeasure := MG.haar ⟨ι tH', hregt⟩
        let : (MG.centralizer ⟨ι tH', hregt⟩).IsMulRightInvariant := MG.rightInvariant ⟨ι tH', hregt⟩
        let : (MG.centralizer ⟨ι tH', hregt⟩).Regular :=
          hkr.symm ▸ inferInstanceAs kr.haar.Regular
        have hC' := isClosed_twistedCentralizer (MonoidHom.id (GeneralLinear (m * d) F))
          continuous_id (ι tH')
        have h := weightedOrbitalIntegral_conjugationBox ω hKGc hKGω hsepG hr hrω hC' μG
          (MG.centralizer ⟨ι tH', hregt⟩) (MG.quotient ⟨ι tH', hregt⟩) (MG.compatible ⟨ι tH', hregt⟩) 1
        refine h.trans ?_
        rw [hkr, HasLargestCompactOpenSubgroup.haar_congr (hcentG hr) kr kG (· ∈ KG),
          Complex.real_smul, mul_one]
      have hLHS : inductionTransferFactor b κ σ e₀ γ'.val *
          normalizedWeightedIntegral MG ω (φ : GeneralLinear (m * d) F → ℂ)
            ⟨ι γ'.val, γ'.property⟩ = δ * mG := by
        rw [hΔγ', hWconj, hωy, hBoxW]
        have hsq := kappa_determinant_cyclicInductionGaloisConjugator_sq (m := m) b κ hσ
        calc (κ (GeneralLinear.determinant C) : ℂ) ^ (i : ℕ) * δ *
              ((κ (GeneralLinear.determinant C) : ℂ) ^ (i : ℕ) * mG) =
            ((κ (GeneralLinear.determinant C) : ℂ) ^ 2) ^ (i : ℕ) * (δ * mG) := by ring
          _ = δ * mG := by rw [hsq, one_pow, one_mul]
      -- The right side.
      have hcongr : orbitalIntegral γ'.val (MH.quotient γ')
            ((∑ j, f j : SchwartzBruhat (GeneralLinear m E)) : GeneralLinear m E → ℂ) =
          orbitalIntegral γ'.val (MH.quotient γ') (f i : GeneralLinear m E → ℂ) := by
        apply orbitalIntegral_congr_orbit
        intro x
        rw [hsum]
        apply Finset.sum_eq_single i
        · intro j _ hji
          show (boxH j).indicator (fun _ => c j) (x⁻¹ * γ'.val * x) = 0
          apply indicator_of_notMem
          intro hx
          obtain ⟨s', hs', hs'conj⟩ := exists_isConj_of_conj_mem_conjugationBox hx
          obtain ⟨w, hw, rfl⟩ := hs'
          have hιw := restrictionEmbedding_eq_galoisTorusEquiv b σ γ j (hregi j) w.val
          have hr'SG : ((e j w.val : glCentralizer (ι γ)) : GeneralLinear (m * d) F) ∈ SG :=
            ⟨⟨e j w.val, hBreg _ hw⟩, hw, rfl⟩
          have hconj1 : IsConj ((e j w.val : glCentralizer (ι γ)) : GeneralLinear (m * d) F)
              (ι γ'.val) := by
            exact (isConj_iff.mpr ⟨C ^ (j : ℕ), hιw.symm⟩).trans 
              ((restrictionEmbedding b m).map_isConj hs'conj)
          have hEq := hsepG _ hr'SG _ hr (hconj1.trans hrconj.symm)
          have hwt : w.val.val = entrywiseAut (σ ^ (j : ℕ)) m tH' := by
            apply restrictionEmbedding_injective' b
            rw [hιw, restrictionEmbedding_entrywiseAut_pow_eq_conj]
            exact congrArg (fun z => C ^ (j : ℕ) * z * (C ^ (j : ℕ))⁻¹) hEq
          refine hji (huniq j ?_)
          show IsConj (entrywiseAut (σ ^ (j : ℕ)) m tH') γ'.val
          rw [← hwt]
          exact hs'conj
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      have hsR : s ∈ regularRestrictionLocus (m := m) b := hregs
      have hconjH : orbitalIntegral γ'.val (MH.quotient γ') (f i : GeneralLinear m E → ℂ) =
          orbitalIntegral s (MH.quotient ⟨s, hsR⟩) (f i : GeneralLinear m E → ℂ) := by
        have h := normalizedWeightedIntegral_eq_of_conj hMH (1 : GeneralLinear m E →* Circle)
          (r := ⟨s, hsR⟩) (s := γ') (x := c₀⁻¹) hγ' (fun _ _ => rfl) (fun _ _ => rfl)
          (f i : GeneralLinear m E → ℂ)
        rw [normalizedWeightedIntegral_of_trivial (M := MH) (1 : GeneralLinear m E →* Circle)
            (f i : GeneralLinear m E → ℂ) γ' (fun _ _ => rfl),
          normalizedWeightedIntegral_of_trivial (M := MH) (1 : GeneralLinear m E →* Circle)
            (f i : GeneralLinear m E → ℂ) ⟨s, hsR⟩ (fun _ _ => rfl),
          weightedOrbitalIntegral_one, weightedOrbitalIntegral_one] at h
        simpa only [MonoidHom.one_apply, Circle.coe_one, inv_one, one_mul] using h
      have hBoxH : orbitalIntegral s (MH.quotient ⟨s, hsR⟩) (f i : GeneralLinear m E → ℂ) =
          (mH i : ℂ) * c i := by
        obtain ⟨ks, hks⟩ := hMH ⟨s, hsR⟩
        let : (MH.centralizer ⟨s, hsR⟩).IsHaarMeasure := MH.haar ⟨s, hsR⟩
        let : (MH.centralizer ⟨s, hsR⟩).IsMulRightInvariant := MH.rightInvariant ⟨s, hsR⟩
        let : (MH.centralizer ⟨s, hsR⟩).Regular := hks.symm ▸ inferInstanceAs ks.haar.Regular
        have hCs := isClosed_twistedCentralizer (MonoidHom.id (GeneralLinear m E))
          continuous_id s
        have h := orbitalIntegral_conjugationBox (hKHc i) (hsepH i) hsSH hCs μH
          (MH.centralizer ⟨s, hsR⟩) (MH.quotient ⟨s, hsR⟩) (MH.compatible ⟨s, hsR⟩) (c i)
        refine h.trans ?_
        rw [hks, HasLargestCompactOpenSubgroup.haar_congr (hcentH i hsSH) ks (kH i) (· ∈ KH i),
          Complex.real_smul]
      have hm : (mH i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmH i)
      rw [hLHS, hcongr, hconjH, hBoxH]
      change δ * (mG : ℂ) = (mH i : ℂ) * (δ * mG / mH i)
      field_simp
    · replace hB : ∀ r ∈ SG, ¬ IsConj r (ι γ'.val) := fun r hr hc => hB ⟨r, hr, hc⟩
      have h0 : ∀ x : GeneralLinear (m * d) F,
          (φ : GeneralLinear (m * d) F → ℂ) (x⁻¹ * ι γ'.val * x) =
            (0 : GeneralLinear (m * d) F → ℂ) (x⁻¹ * ι γ'.val * x) := by
        intro x
        rw [hφ_eq, Pi.zero_apply]
        apply indicator_of_notMem
        intro hx
        obtain ⟨r, hr, hrc⟩ := exists_isConj_of_conj_mem_conjugationBox hx
        exact hB r hr hrc
      have hW0 : normalizedWeightedIntegral MG ω (φ : GeneralLinear (m * d) F → ℂ)
          ⟨ι γ'.val, γ'.property⟩ = 0 := by
        rw [normalizedWeightedIntegral_congr_orbit (M := MG) ω
          (⟨ι γ'.val, γ'.property⟩ : {r : GeneralLinear (m * d) F | IsRegularSemisimple r}) h0,
          normalizedWeightedIntegral_zero]
      have hO0 : orbitalIntegral γ'.val (MH.quotient γ')
          ((∑ j, f j : SchwartzBruhat (GeneralLinear m E)) : GeneralLinear m E → ℂ) = 0 := by
        apply orbitalIntegral_eq_zero_of_orbit
        intro x
        rw [hsum]
        apply Finset.sum_eq_zero
        intro j _
        show (boxH j).indicator (fun _ => c j) (x⁻¹ * γ'.val * x) = 0
        apply indicator_of_notMem
        intro hx
        obtain ⟨s', hs', hs'conj⟩ := exists_isConj_of_conj_mem_conjugationBox hx
        obtain ⟨w, hw, rfl⟩ := hs'
        have hιw := restrictionEmbedding_eq_galoisTorusEquiv b σ γ j (hregi j) w.val
        have hr'SG : ((e j w.val : glCentralizer (ι γ)) : GeneralLinear (m * d) F) ∈ SG :=
          ⟨⟨e j w.val, hBreg _ hw⟩, hw, rfl⟩
        apply hB _ hr'SG
        exact (isConj_iff.mpr ⟨C ^ (j : ℕ), hιw.symm⟩).trans 
              ((restrictionEmbedding b m).map_isConj hs'conj)
      rw [hW0, hO0, mul_zero]
  -- Supports.
  have hφU : Function.support (φ : GeneralLinear (m * d) F → ℂ) ⊆ U := by
    rw [hφ_eq]
    exact support_indicator_subset.trans
      ((conjugationBox_mono _ (image_mono hBGW)).trans hWGU)
  have hfU (i : Fin d) : Function.support (f i : GeneralLinear m E → ℂ) ⊆ U' i := by
    rw [hf_eq]
    exact support_indicator_subset.trans
      ((conjugationBox_mono _ (image_mono (hBHW i))).trans (hWHU i))
  have hregφ : IsRegularSupported (φ : GeneralLinear (m * d) F → ℂ) := by
    intro g hg
    have hg' : g ∈ boxG := by
      rw [hφ_eq] at hg
      exact support_indicator_subset hg
    obtain ⟨r, hr, hrg⟩ := exists_isConj_of_mem_conjugationBox hg'
    obtain ⟨c', rfl⟩ := isConj_iff.mp hrg
    obtain ⟨t, -, rfl⟩ := hr
    exact hconjreg' _ _ t.property
  have hregf : ∀ h : GeneralLinear m E,
      (∑ i, f i : SchwartzBruhat (GeneralLinear m E)) h ≠ 0 → IsRegularSemisimple (ι h) := by
    intro h hh
    rw [hsum] at hh
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    have hj' : h ∈ boxH j := by
      have hj'' : h ∈ Function.support (f j : GeneralLinear m E → ℂ) := hj
      rw [hf_eq] at hj''
      exact support_indicator_subset hj''
    obtain ⟨s', hs', hs'c⟩ := exists_isConj_of_mem_conjugationBox hj'
    obtain ⟨w, hw, rfl⟩ := hs'
    obtain ⟨c', rfl⟩ := isConj_iff.mp hs'c
    rw [map_mul, map_mul, map_inv]
    have hιw := restrictionEmbedding_eq_galoisTorusEquiv b σ γ j (hregi j) w.val
    have hregw : IsRegularSemisimple (ι w.val.val) := by
      rw [hιw]
      exact hconjreg' _ _ (hBreg _ hw)
    exact hconjreg' _ _ hregw
  -- Integrals.
  have hintφ : (∫ x, φ x ∂μG) = ((μG boxG).toReal : ℂ) := by
    change (∫ x, boxG.indicator (fun _ => (1 : ℂ)) x ∂μG) = _
    rw [integral_indicator_const (1 : ℂ) hboxGo.measurableSet, measureReal_def,
      Complex.real_smul, mul_one]
  have hintf (i : Fin d) : (∫ x, f i x ∂μH) = ((μH (boxH i)).toReal : ℂ) * c i := by
    change (∫ x, (boxH i).indicator (fun _ => c i) x ∂μH) = _
    rw [integral_indicator_const (c i) (hboxHo i).measurableSet, measureReal_def,
      Complex.real_smul]
  have hembG : MeasurableEmbedding (Subtype.val : TG.regularPoints → glCentralizer (ι γ)) :=
    MeasurableEmbedding.subtype_coe hRegOpenG.measurableSet
  have hvol (i : Fin d) :
      (kH i).haar.comap Subtype.val (BH i) = kG.haar.comap Subtype.val BG := by
    have hembH : MeasurableEmbedding
        (Subtype.val : (TH i).regularPoints → glCentralizer (γi i)) :=
      MeasurableEmbedding.subtype_coe (hRegOpenH i).measurableSet
    have himG : (Subtype.val : TG.regularPoints → glCentralizer (ι γ)) '' BG = B := by
      ext t
      constructor
      · rintro ⟨t', ht', rfl⟩
        exact ht'
      · intro ht
        exact ⟨⟨t, hBreg t ht⟩, ht, rfl⟩
    have himH : (Subtype.val : (TH i).regularPoints → glCentralizer (γi i)) '' BH i =
        (e i) ⁻¹' B := by
      ext x
      constructor
      · rintro ⟨x', hx', rfl⟩
        exact hx'
      · intro hx
        exact ⟨⟨x, hreg_of_e i x hx⟩, hx, rfl⟩
    rw [hembG.comap_apply, hembH.comap_apply, himG, himH,
      ← Measure.map_apply (show Measurable (e i) from (e i).continuous.measurable)
        hBo.measurableSet,
      (kH i).map_haar kG (e i)]
  set vol : ℝ := (kG.haar.comap Subtype.val BG).toReal with hvol_def
  have hμG : (μG boxG).toReal = (TG.discriminantWeight tG : ℝ) * (mG * vol) := by
    rw [hboxGm, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_mul]
  have hμH (i : Fin d) :
      (μH (boxH i)).toReal = ((TH i).discriminantWeight (tH i) : ℝ) * (mH i * vol) := by
    rw [hboxHm i, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_mul, hvol i]
  let DG : ℝ := LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ι γ))
  let DH : ℝ := LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F (weylDiscriminant γ))
  have hwtG : (TG.discriminantWeight tG : ℝ) = DG := rfl
  have hwtH (i : Fin d) : ((TH i).discriminantWeight (tH i) : ℝ) = DH := by
    change LocalField.residueNormalizedAbsoluteValue E
      (weylDiscriminant (entrywiseAut (σ ^ (i : ℕ)) m γ)) = DH
    have hD : weylDiscriminant (entrywiseAut (σ ^ (i : ℕ)) m γ) =
        (σ ^ (i : ℕ)) (weylDiscriminant γ) :=
      (map_weylDiscriminant (σ ^ (i : ℕ)).toRingHom γ).symm
    rw [hD, ← TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F),
      Algebra.norm_eq_of_algEquiv]
  have hDH (i : Fin d) : DH ≠ 0 := by
    rw [← hwtH i]
    exact NNReal.coe_ne_zero.mpr ((TH i).discriminantWeight_pos (tH i)
      ((TH i).weylDiscriminant_ne_zero (tH i))).ne'
  have hstar : star δ * δ = ((DG / DH : ℝ) : ℂ) :=
    star_inductionTransferFactor_mul b κ hσ he hfix hreg
  have hident (i : Fin d) : (∫ x, f i x ∂μH) * star δ = (∫ x, φ x ∂μG) := by
    rw [hintf, hintφ, hμH, hμG, hwtH, hwtG]
    have hm : (mH i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmH i)
    have hD : (DH : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hDH i)
    have key : (δ : ℂ) * star δ = (DG : ℂ) / DH := by
      rw [mul_comm, hstar, Complex.ofReal_div]
    change ((DH * (mH i * vol) : ℝ) : ℂ) * (δ * mG / mH i) * star δ =
      ((DG * (mG * vol) : ℝ) : ℂ)
    push_cast
    calc (DH : ℂ) * ((mH i : ℂ) * vol) * (δ * mG / mH i) * star δ
        = (DH : ℂ) * vol * mG * ((mH i : ℂ) / mH i) * (δ * star δ) := by ring
      _ = (DH : ℂ) * vol * mG * (DG / DH) := by rw [div_self hm, mul_one, key]
      _ = DG * (mG * vol) := by field_simp
  -- The total mass.
  have ha : ((μG boxG).toReal : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply ENNReal.toReal_ne_zero.mpr
    exact ⟨hboxGo.measure_ne_zero μG ⟨ι γ, mem_conjugationBox_of_mem ⟨tG, htB, rfl⟩⟩,
      hboxGc.measure_lt_top.ne⟩
  exact ⟨φ, f, ((μG boxG).toReal : ℂ), hregφ, hregf, hmatch, hφU, hfU, ha, hintφ,
    fun i => (hident i).trans hintφ⟩

end Main

end Langlands.BaseChange
