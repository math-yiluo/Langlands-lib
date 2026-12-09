import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSplitCenterSmoothIntegrability
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCharacterMeasure

/-! # Fourier inversion over the split centre on an orbit of a literal semistandard Levi -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open Langlands.HarmonicAnalysis.TorusFourier

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {p : SemistandardSpectralIndex i} (m : LeviModel p)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

local instance orbitInversionModelAffineHom : IsAffineHom m.scheme.X.hom :=
  m.reductive.isAffineHom
local instance orbitInversionModelAffine : IsAffine m.scheme.X.left :=
  isAffine_of_isAffineHom m.scheme.X.hom
local instance orbitInversionModelSmooth : Smooth m.scheme.X.hom := m.reductive.smooth
local instance orbitInversionModelFiniteType : LocallyOfFiniteType m.scheme.X.hom :=
  inferInstance
local instance orbitInversionModelTopology : TopologicalSpace (rationalPoints m.scheme) :=
  rationalPointTopology F m.scheme.X
local instance orbitInversionModelNonarchimedean :
    NonarchimedeanGroup (rationalPoints m.scheme) :=
  rationalPoints_nonarchimedeanGroup m.scheme

set_option hygiene false in
local notation "𝐌" => levi p
set_option hygiene false in
local notation "𝐋" => m.scheme
set_option hygiene false in
local notation "νM" => m.normCharacters
set_option hygiene false in
local notation "νL" => (fun ψ => (rationalNormCharacters 𝐋 ψ).toMul)
set_option hygiene false in
local notation "eM" => m.pointHomeomorph
set_option hygiene false in
local notation "eX" => unitaryCharacterHomeomorph m

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
  (s : T.toGrp ⟶ 𝐋)

set_option hygiene false in
local notation "CM" => m.splitCenter s
set_option hygiene false in
local notation "CL" => (rationalPoints.map s).range

/-- The split centre of the literal Levi is the image of the intrinsic split centre under the
point homeomorphism `eM` of the model; this is the restriction of `eM`. -/
def splitCenterHomeomorph : CL ≃ₜ* CM where
  toMulEquiv := (eM).toMulEquiv.subgroupMap CL
  continuous_toFun := ((eM).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((eM).symm.continuous.comp continuous_subtype_val).subtype_mk _

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom]
  [IsAffine T.X.left] in
@[simp]
theorem splitCenterHomeomorph_coe (a : CL) :
    ((splitCenterHomeomorph m s a : CM) : 𝐌) = eM a := rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom]
  [IsAffine T.X.left] in
@[simp]
theorem splitCenterHomeomorph_symm_coe (b : CM) :
    (((splitCenterHomeomorph m s).symm b : CL) : rationalPoints 𝐋) = (eM).symm b := rfl

omit [LocallyOfFiniteType G.X.hom] [IsAffine T.X.left] in
/-- Membership in the common kernel `M¹` of the norm characters is read through `eM`. -/
theorem splitCenterHomeomorph_mem_commonNormKernel (a : CL) :
    ((splitCenterHomeomorph m s a : CM) : 𝐌) ∈ commonNormKernel νM ↔
      (a : rationalPoints 𝐋) ∈ rationalCommonNormKernel 𝐋 := by
  rw [mem_commonNormKernel, rationalCommonNormKernel, mem_commonNormKernel]
  refine forall_congr' fun ψ => ?_
  rw [splitCenterHomeomorph_coe]
  show (rationalNormCharacters 𝐋 ψ).toMul ((eM).symm (eM a)) = 1 ↔ _
  rw [ContinuousMulEquiv.symm_apply_apply]

variable (hs : IsSplitComponent s) (hindex : (RenardCartan.splitValuationImage s).FiniteIndex)
  [(m.splitCenter s).Normal] [(rationalPoints.map s).range.Normal]

local instance orbitInversionIntrinsicQuotientMeasurable :
    MeasurableSpace (rationalPoints 𝐋 ⧸ (rationalPoints.map s).range) := borel _
local instance orbitInversionIntrinsicQuotientBorel :
    BorelSpace (rationalPoints 𝐋 ⧸ (rationalPoints.map s).range) := ⟨rfl⟩

variable [MeasurableSpace (𝐌 ⧸ m.splitCenter s)] [BorelSpace (𝐌 ⧸ m.splitCenter s)]
  (mu : Measure (𝐌 ⧸ m.splitCenter s)) [mu.IsHaarMeasure]

set_option hygiene false in
local notation "hCM" => m.splitCenter_le_center s hs
set_option hygiene false in
local notation "hCL" => hs.isCentralSplitTorus.isCentral.range_le_center
set_option hygiene false in
local notation "muL" => intrinsicQuotientHaar m s mu

variable (omega : DiscreteSeriesClass.{u, uV} CM hCM mu)

set_option hygiene false in
local notation "omegaL" => intrinsicDiscreteSeriesClass m s hs mu omega
set_option hygiene false in
local notation "Orb" => discreteSeriesOrbit CM hCM mu νM omega
set_option hygiene false in
local notation "eO" => orbitHomeomorph m s hs mu omega
set_option hygiene false in
local notation "eC" => splitCenterHomeomorph m s

/-- Waldspurger's integrand of the case `M = G` of the proof of Proposition VII.2.1 (displayed
on printed p. 317, evaluated by Fourier inversion on printed p. 318) on an orbit `O` of the
literal Levi `M`: `a ↦ η(a⁻¹) ∫_O Φ(ω) cc(ω)(a) dω` on the split centre `A_M`, for the
normalized orbit measure `normalizedOrbitMeasure`. -/
def orbitInversionIntegrand (cc : Orb → CM →* Circle) (eta : CM →* Circle) (Φ : Orb → ℂ)
    (a : CM) : ℂ :=
  ((eta a⁻¹ : Circle) : ℂ) *
    ∫ ω, Φ ω * ((cc ω a : Circle) : ℂ) ∂normalizedOrbitMeasure m s hs hindex mu omega

/-- The literal integrand at `eC a` is the integrand of `RationalOrbitFourierInversion` on the
model, at `a`, for the transported family of characters, character and function. -/
theorem orbitInversionIntegrand_splitCenterHomeomorph (cc : Orb → CM →* Circle)
    (eta : CM →* Circle) (Φ : Orb → ℂ) (a : CL) :
    orbitInversionIntegrand m s hs hindex mu omega cc eta Φ (eC a) =
      rationalOrbitInversionIntegrand s hs.isCentralSplitTorus.isCentral muL hindex omegaL
        (fun ω => (cc (eO ω)).comp (eC).toMulEquiv.toMonoidHom)
        (eta.comp (eC).toMulEquiv.toMonoidHom) (fun ω => Φ (eO ω)) a := by
  unfold orbitInversionIntegrand rationalOrbitInversionIntegrand normalizedOrbitMeasure
  rw [show (Measure.map (eO) (rationalNormalizedDiscreteSeriesOrbitMeasure s
      hs.isCentralSplitTorus.isCentral muL hindex omegaL)) =
      Measure.map (eO).toMeasurableEquiv (rationalNormalizedDiscreteSeriesOrbitMeasure s
      hs.isCentralSplitTorus.isCentral muL hindex omegaL) from rfl, integral_map_equiv]
  rw [← map_inv]
  rfl

omit [IsAffine T.X.left] in
/-- The twist law of the literal central characters transports to the model: if
`cc(χ ω₀) = χ|_{A_M} · c` on the literal orbit, then the transported family satisfies the twist
law of `RationalOrbitFourierInversion` with the transported character `c ∘ eC`. -/
theorem orbitInversion_twist_transport (cc : Orb → CM →* Circle) (c : CM →* Circle)
    (hcc : ∀ χ a, ((cc (discreteSeriesOrbitMap CM hCM mu νM omega χ) a : Circle) : ℂ) =
      ((χ.val (a : 𝐌) : ℂˣ) : ℂ) * (c a : ℂ))
    (z : unitaryUnramifiedCharacters νL) (a : CL) :
    ((((cc (eO (discreteSeriesOrbitMap CL hCL muL νL omegaL z))).comp
        (eC).toMulEquiv.toMonoidHom) a : Circle) : ℂ) =
      ((z.val (a : rationalPoints 𝐋) : ℂˣ) : ℂ) *
        ((c.comp (eC).toMulEquiv.toMonoidHom) a : ℂ) := by
  rw [orbitHomeomorph_orbitMap]
  simp only [MonoidHom.comp_apply]
  rw [show (eC).toMulEquiv.toMonoidHom a = eC a from rfl, hcc]
  have hz : ((((eX) z).val ((eC a : CM) : 𝐌) : ℂˣ) : ℂ) =
      ((z.val (a : rationalPoints 𝐋) : ℂˣ) : ℂ) := by
    show ((z.val ((eM).symm (eM a)) : ℂˣ) : ℂ) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [hz]

/-- **Fourier inversion over `A_M` on an orbit of the literal Levi** (Waldspurger, proof of
Proposition VII.2.1, case `M = G`, printed pp. 317–318): if `η = c` on `A_M ∩ M¹`, where `c`
gives the restrictions to `A_M` of the central characters through the twist law
`cc(χ ω₀) = χ|_{A_M} · c`, `Φ` is continuous on the orbit and the integrand is integrable, then
`∫_{A_M} η(a⁻¹) ∫_O Φ(ω) cc(ω)(a) dω da = (ν(A_M ∩ M¹).toReal : ℂ) ∑_{ω ∈ O ; cc ω = η} Φ(ω)`.
The left invariant measure `ν` may give `A_M ∩ M¹` infinite mass, in which case the real mass
`toReal` is `0`. -/
theorem integral_orbitInversionIntegrand [MeasurableSpace CM] [BorelSpace CM]
    (ν : Measure CM) [ν.IsMulLeftInvariant] (cc : Orb → CM →* Circle) (c eta : CM →* Circle)
    (hcc : ∀ χ a, ((cc (discreteSeriesOrbitMap CM hCM mu νM omega χ) a : Circle) : ℂ) =
      ((χ.val (a : 𝐌) : ℂˣ) : ℂ) * (c a : ℂ))
    (h : ∀ b : CM, (b : 𝐌) ∈ commonNormKernel νM → eta b = c b)
    {Φ : Orb → ℂ} (hΦ : Continuous Φ)
    (hint : Integrable (orbitInversionIntegrand m s hs hindex mu omega cc eta Φ) ν) :
    ∫ a, orbitInversionIntegrand m s hs hindex mu omega cc eta Φ a ∂ν =
      ((ν (Subtype.val ⁻¹' (commonNormKernel νM : Set 𝐌))).toReal : ℂ) *
        ∑ᶠ ω ∈ {ω | cc ω = eta}, Φ ω := by
  let : MeasurableSpace CL := borel CL
  have : BorelSpace CL := ⟨rfl⟩
  let E : CL ≃ᵐ CM := (eC).toHomeomorph.toMeasurableEquiv
  let eCm : CL →* CM := (eC).toMulEquiv.toMonoidHom
  let nuL : Measure CL := Measure.map E.symm ν
  have : nuL.IsMulLeftInvariant :=
    isMulLeftInvariant_map (eC).symm.toMulEquiv.toMonoidHom.toMulHom
      (eC).symm.continuous.measurable (eC).symm.surjective
  let ccL : discreteSeriesOrbit CL hCL muL νL omegaL → CL →* Circle :=
    fun ω => (cc (eO ω)).comp eCm
  have hccL := orbitInversion_twist_transport m s hs mu omega cc c hcc
  have hL : ∀ b : CL, (b : rationalPoints 𝐋) ∈ rationalCommonNormKernel 𝐋 →
      eta.comp eCm b = c.comp eCm b := fun b hb =>
    h (eC b) ((splitCenterHomeomorph_mem_commonNormKernel m s b).mpr hb)
  have hΦL : Continuous fun ω => Φ (eO ω) := hΦ.comp (eO).continuous
  have hfun : ∀ a : CL, orbitInversionIntegrand m s hs hindex mu omega cc eta Φ (E a) =
      rationalOrbitInversionIntegrand s hs.isCentralSplitTorus.isCentral muL hindex omegaL ccL
        (eta.comp eCm) (fun ω => Φ (eO ω)) a :=
    orbitInversionIntegrand_splitCenterHomeomorph m s hs hindex mu omega cc eta Φ
  have hintL : Integrable (rationalOrbitInversionIntegrand s hs.isCentralSplitTorus.isCentral
      muL hindex omegaL ccL (eta.comp eCm) (fun ω => Φ (eO ω))) nuL := by
    rw [integrable_map_equiv]
    refine hint.congr (ae_of_all _ fun b => ?_)
    simp only [Function.comp_apply, ← hfun, E, MeasurableEquiv.apply_symm_apply]
  have hmain := integral_rationalOrbitInversionIntegrand s hs.isCentralSplitTorus.isCentral muL
    hindex m.reductive omegaL nuL ccL (c.comp eCm) (eta.comp eCm) hccL hL hΦL hintL
  have hint_eq : ∫ a, orbitInversionIntegrand m s hs hindex mu omega cc eta Φ a ∂ν =
      ∫ a, rationalOrbitInversionIntegrand s hs.isCentralSplitTorus.isCentral muL hindex omegaL
        ccL (eta.comp eCm) (fun ω => Φ (eO ω)) a ∂nuL := by
    rw [integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only [← hfun, E, MeasurableEquiv.apply_symm_apply]
  have hmass : nuL (Subtype.val ⁻¹'
      (rationalCommonNormKernel 𝐋 : Set (rationalPoints 𝐋))) =
      ν (Subtype.val ⁻¹' (commonNormKernel νM : Set 𝐌)) := by
    rw [MeasurableEquiv.map_apply]
    congr 1
    ext b
    simp only [Set.mem_preimage, SetLike.mem_coe]
    rw [← splitCenterHomeomorph_mem_commonNormKernel m s (E.symm b)]
    show ((eC ((eC).symm b) : CM) : 𝐌) ∈ commonNormKernel νM ↔ (b : 𝐌) ∈ commonNormKernel νM
    rw [ContinuousMulEquiv.apply_symm_apply]
  have hsum : ∑ᶠ ω ∈ {ω | ccL ω = eta.comp eCm}, Φ (eO ω) =
      ∑ᶠ ω ∈ {ω | cc ω = eta}, Φ ω :=
    finsum_mem_eq_of_bijOn (eO) ((eO).toEquiv.bijOn fun ω =>
      (MonoidHom.cancel_right (eC).surjective).symm) fun _ _ => rfl
  rw [hint_eq, hmain, hmass, hsum]

/-- **Vanishing for different restrictions to `A_M ∩ M¹`**: if `η ≠ c` at a point of
`A_M ∩ M¹`, where `c` gives the central characters through the twist law
`cc(χ ω₀) = χ|_{A_M} · c`, the integral over `A_M` of the literal orbit integrand vanishes for
continuous `Φ`. -/
theorem integral_orbitInversionIntegrand_eq_zero [MeasurableSpace CM] [BorelSpace CM]
    (ν : Measure CM) [ν.IsMulLeftInvariant] (cc : Orb → CM →* Circle) (c eta : CM →* Circle)
    (hcc : ∀ χ a, ((cc (discreteSeriesOrbitMap CM hCM mu νM omega χ) a : Circle) : ℂ) =
      ((χ.val (a : 𝐌) : ℂˣ) : ℂ) * (c a : ℂ))
    (h : ∃ b : CM, (b : 𝐌) ∈ commonNormKernel νM ∧ eta b ≠ c b)
    {Φ : Orb → ℂ} (hΦ : Continuous Φ) :
    ∫ a, orbitInversionIntegrand m s hs hindex mu omega cc eta Φ a ∂ν = 0 := by
  let : MeasurableSpace CL := borel CL
  have : BorelSpace CL := ⟨rfl⟩
  let E : CL ≃ᵐ CM := (eC).toHomeomorph.toMeasurableEquiv
  let eCm : CL →* CM := (eC).toMulEquiv.toMonoidHom
  let nuL : Measure CL := Measure.map E.symm ν
  have : nuL.IsMulLeftInvariant :=
    isMulLeftInvariant_map (eC).symm.toMulEquiv.toMonoidHom.toMulHom
      (eC).symm.continuous.measurable (eC).symm.surjective
  let ccL : discreteSeriesOrbit CL hCL muL νL omegaL → CL →* Circle :=
    fun ω => (cc (eO ω)).comp eCm
  have hccL := orbitInversion_twist_transport m s hs mu omega cc c hcc
  obtain ⟨b, hb, hne⟩ := h
  have hL : ∃ b' : CL, (b' : rationalPoints 𝐋) ∈ rationalCommonNormKernel 𝐋 ∧
      eta.comp eCm b' ≠ c.comp eCm b' := by
    refine ⟨(eC).symm b, ?_, ?_⟩
    · rw [← splitCenterHomeomorph_mem_commonNormKernel m s ((eC).symm b)]
      show ((eC ((eC).symm b) : CM) : 𝐌) ∈ commonNormKernel νM
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact hb
    · show eta (eC ((eC).symm b)) ≠ c (eC ((eC).symm b))
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact hne
  have hΦL : Continuous fun ω => Φ (eO ω) := hΦ.comp (eO).continuous
  have hfun : ∀ a : CL, orbitInversionIntegrand m s hs hindex mu omega cc eta Φ (E a) =
      rationalOrbitInversionIntegrand s hs.isCentralSplitTorus.isCentral muL hindex omegaL ccL
        (eta.comp eCm) (fun ω => Φ (eO ω)) a :=
    orbitInversionIntegrand_splitCenterHomeomorph m s hs hindex mu omega cc eta Φ
  have hint_eq : ∫ a, orbitInversionIntegrand m s hs hindex mu omega cc eta Φ a ∂ν =
      ∫ a, rationalOrbitInversionIntegrand s hs.isCentralSplitTorus.isCentral muL hindex omegaL
        ccL (eta.comp eCm) (fun ω => Φ (eO ω)) a ∂nuL := by
    rw [integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only [← hfun, E, MeasurableEquiv.apply_symm_apply]
  rw [hint_eq]
  exact integral_rationalOrbitInversionIntegrand_eq_zero s hs.isCentralSplitTorus.isCentral muL
    hindex m.reductive omegaL nuL ccL (c.comp eCm) (eta.comp eCm) hccL hL hΦL

/-- **Fourier inversion over `A_M` on an orbit of the literal Levi, in both cases**: under the
twist law `cc(χ ω₀) = χ|_{A_M} · c`, for continuous `Φ` and an integrable integrand,
`∫_{A_M} η(a⁻¹) ∫_O Φ(ω) cc(ω)(a) dω da = (ν(A_M ∩ M¹).toReal : ℂ) ∑_{ω ∈ O ; cc ω = η} Φ(ω)`,
with the real mass `toReal` of a possibly infinite left invariant measure. If `η` differs
from `c` on `A_M ∩ M¹`, both sides vanish: no `ω` has `cc ω = η`, since unitary unramified
characters are trivial on `M¹`. -/
theorem integral_orbitInversionIntegrand_eq_finsum [MeasurableSpace CM] [BorelSpace CM]
    (ν : Measure CM) [ν.IsMulLeftInvariant] (cc : Orb → CM →* Circle) (c eta : CM →* Circle)
    (hcc : ∀ χ a, ((cc (discreteSeriesOrbitMap CM hCM mu νM omega χ) a : Circle) : ℂ) =
      ((χ.val (a : 𝐌) : ℂˣ) : ℂ) * (c a : ℂ))
    {Φ : Orb → ℂ} (hΦ : Continuous Φ)
    (hint : Integrable (orbitInversionIntegrand m s hs hindex mu omega cc eta Φ) ν) :
    ∫ a, orbitInversionIntegrand m s hs hindex mu omega cc eta Φ a ∂ν =
      ((ν (Subtype.val ⁻¹' (commonNormKernel νM : Set 𝐌))).toReal : ℂ) *
        ∑ᶠ ω ∈ {ω | cc ω = eta}, Φ ω := by
  by_cases h : ∀ b : CM, (b : 𝐌) ∈ commonNormKernel νM → eta b = c b
  · exact integral_orbitInversionIntegrand m s hs hindex mu omega ν cc c eta hcc h hΦ hint
  · push Not at h
    obtain ⟨b, hb, hne⟩ := h
    have hempty : {ω | cc ω = eta} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨χ, rfl⟩ := (isOpenQuotientMap_discreteSeriesOrbitMap _ _ _ _ omega).surjective ω
      have hω' : cc (discreteSeriesOrbitMap CM hCM mu νM omega χ) = eta := hω
      have h1 : ((χ.val (b : 𝐌) : ℂˣ) : ℂ) = 1 := by
        rw [show χ.val (b : 𝐌) = 1 from χ.2.1 hb, Units.val_one]
      refine hne (Circle.ext ?_)
      rw [← hω', hcc χ b, h1, one_mul]
    rw [integral_orbitInversionIntegrand_eq_zero m s hs hindex mu omega ν cc c eta hcc
      ⟨b, hb, hne⟩ hΦ, hempty, finsum_mem_empty, mul_zero]

/-- **Integrability of the literal orbit integrand from smoothness**: for a left invariant
measure `ν` on `A_M` with `ν(A_M ∩ M¹) < ∞`, continuous `c` and `η`, the twist law
`cc(χ ω₀) = χ|_{A_M} · c` and a continuous `Φ` whose pullback to the torus of circle
coordinates `m.unitaryCoordinates` of `Im X(M)` under the orbit map is smooth, the integrand
`a ↦ η(a⁻¹) ∫_O Φ(ω) cc(ω)(a) dω` is integrable on `A_M`. -/
theorem integrable_orbitInversionIntegrand [MeasurableSpace CM] [BorelSpace CM]
    (ν : Measure CM) [ν.IsMulLeftInvariant]
    (hfin : ν (Subtype.val ⁻¹' (commonNormKernel νM : Set 𝐌)) < ∞)
    (cc : Orb → CM →* Circle) (c eta : CM →* Circle) (hc : Continuous c)
    (heta : Continuous eta)
    (hcc : ∀ χ a, ((cc (discreteSeriesOrbitMap CM hCM mu νM omega χ) a : Circle) : ℂ) =
      ((χ.val (a : 𝐌) : ℂˣ) : ℂ) * (c a : ℂ))
    {Φ : Orb → ℂ} (hΦ : Continuous Φ)
    (hsmooth : IsSmoothFiniteTorusFunction fun z =>
      Φ (discreteSeriesOrbitMap CM hCM mu νM omega (m.unitaryCoordinates.symm z))) :
    Integrable (orbitInversionIntegrand m s hs hindex mu omega cc eta Φ) ν := by
  let : MeasurableSpace CL := borel CL
  have : BorelSpace CL := ⟨rfl⟩
  let E : CL ≃ᵐ CM := (eC).toHomeomorph.toMeasurableEquiv
  let eCm : CL →* CM := (eC).toMulEquiv.toMonoidHom
  let nuL : Measure CL := Measure.map E.symm ν
  have : nuL.IsMulLeftInvariant :=
    isMulLeftInvariant_map (eC).symm.toMulEquiv.toMonoidHom.toMulHom
      (eC).symm.continuous.measurable (eC).symm.surjective
  let ccL : discreteSeriesOrbit CL hCL muL νL omegaL → CL →* Circle :=
    fun ω => (cc (eO ω)).comp eCm
  have hccL := orbitInversion_twist_transport m s hs mu omega cc c hcc
  have hΦL : Continuous fun ω => Φ (eO ω) := hΦ.comp (eO).continuous
  have hfun : ∀ a : CL, orbitInversionIntegrand m s hs hindex mu omega cc eta Φ (E a) =
      rationalOrbitInversionIntegrand s hs.isCentralSplitTorus.isCentral muL hindex omegaL ccL
        (eta.comp eCm) (fun ω => Φ (eO ω)) a :=
    orbitInversionIntegrand_splitCenterHomeomorph m s hs hindex mu omega cc eta Φ
  have hmass : nuL (Subtype.val ⁻¹'
      (rationalCommonNormKernel 𝐋 : Set (rationalPoints 𝐋))) =
      ν (Subtype.val ⁻¹' (commonNormKernel νM : Set 𝐌)) := by
    rw [MeasurableEquiv.map_apply]
    congr 1
    ext b
    simp only [Set.mem_preimage, SetLike.mem_coe]
    rw [← splitCenterHomeomorph_mem_commonNormKernel m s (E.symm b)]
    show ((eC ((eC).symm b) : CM) : 𝐌) ∈ commonNormKernel νM ↔ (b : 𝐌) ∈ commonNormKernel νM
    rw [ContinuousMulEquiv.apply_symm_apply]
  have hsmoothL : IsSmoothFiniteTorusFunction fun z => Φ (eO (discreteSeriesOrbitMap CL hCL
      muL νL omegaL
      ((rationalCanonicalUnitaryUnramifiedCharacterCoordinates 𝐋 m.reductive).symm z))) := by
    have hfz : (fun z => Φ (eO (discreteSeriesOrbitMap CL hCL muL νL omegaL
        ((rationalCanonicalUnitaryUnramifiedCharacterCoordinates 𝐋 m.reductive).symm z)))) =
        fun z => Φ (discreteSeriesOrbitMap CM hCM mu νM omega (m.unitaryCoordinates.symm z)) :=
      funext fun z => by
        rw [orbitHomeomorph_orbitMap]
        rfl
    rw [hfz]
    exact hsmooth
  have hintL := integrable_rationalOrbitInversionIntegrand s hs.isCentralSplitTorus.isCentral
    hindex muL m.reductive omegaL nuL (hmass ▸ hfin) ccL (c.comp eCm) (eta.comp eCm)
    (hc.comp (eC).continuous) (heta.comp (eC).continuous) hccL hΦL hsmoothL
  rw [integrable_map_equiv] at hintL
  refine hintL.congr (ae_of_all _ fun b => ?_)
  simp only [Function.comp_apply, ← hfun, E, MeasurableEquiv.apply_symm_apply]

include hindex in
/-- **Finiteness of the central fibres of a literal orbit**: under the twist law
`cc(χ ω₀) = χ|_{A_M} · c`, the classes `ω ∈ O` with `cc ω = η` form a finite set. Through the
model it is the image of the set of `χ ∈ Im X(M)` with `χ|_{A_M} · c = η`, which is finite since
the characters of `Im X(M)` trivial on `A_M` form a finite group. -/
theorem finite_setOf_orbitCentral_eq (cc : Orb → CM →* Circle) (c eta : CM →* Circle)
    (hcc : ∀ χ a, ((cc (discreteSeriesOrbitMap CM hCM mu νM omega χ) a : Circle) : ℂ) =
      ((χ.val (a : 𝐌) : ℂˣ) : ℂ) * (c a : ℂ)) :
    {ω | cc ω = eta}.Finite := by
  let eCm : CL →* CM := (eC).toMulEquiv.toMonoidHom
  have hccL := orbitInversion_twist_transport m s hs mu omega cc c hcc
  refine (((finite_setOf_unitaryUnramifiedCharacter_mul_eq s hs.isCentralSplitTorus.isCentral
    hindex (c.comp eCm) (eta.comp eCm)).image
      (discreteSeriesOrbitMap CL hCL muL νL omegaL)).image (eO)).subset ?_
  intro ω hω
  obtain ⟨ω', rfl⟩ := (eO).surjective ω
  obtain ⟨z, rfl⟩ := (isOpenQuotientMap_discreteSeriesOrbitMap _ _ _ _ omegaL).surjective ω'
  refine ⟨_, ⟨z, fun a => ?_, rfl⟩, rfl⟩
  have hω' : cc (eO (discreteSeriesOrbitMap CL hCL muL νL omegaL z)) = eta := hω
  rw [← hccL z a, hω']

end Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure
