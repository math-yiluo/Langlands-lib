import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussArithmeticComplex
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussTestFamily
import Langlands.Covering.KazhdanPatterson.KPArchimedeanTensorSmooth

/-! # The complex Whittaker factors as local sections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField KTheory Filter _root_.MeasureTheory Langlands.Archimedean
open Langlands.Global (Adeles InfiniteAdelicGL ArchimedeanGL ArchimedeanMatrix ArchimedeanPlaceModel
  archimedeanGLCoordinates)
open Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear (upperUnipotent transvectionUnit)
open Langlands.GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open KPRankTwoGaussExpansion
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (Langlands.Global.FinitePlace K)}

local notation "D" => C.datum
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "P" => Fin 2 → ℂ
local notation "E[" p "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D (Sum.inr p))
local notation "J[" p "]" => C.gaussComplexCoverEquiv (IsTotallyComplex.isComplex p)
local notation "Q[" p "]" => kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
local notation "ec[" p "]" => InfinitePlace.Completion.ringEquivComplexOfIsComplex
  (IsTotallyComplex.isComplex p)
local notation "δ[" p "]" => kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
  (C.gaussComplexAdelicPlaceLift p) (C.gaussComplexAdelicPlaceLift_projection p)

/-- Pull back a complex principal-series section in the arithmetic split cover coordinates. -/
def gaussComplexTestVector (ε : rootsOfUnity n K →* ℂˣ)
    (p : InfinitePlace K) (f : G → ℂ) : E[p] → ℂ :=
  kpRankTwoGaussComplexCoverSection J[p] ε f

theorem gaussComplexTestVector_ne_zero (ε : rootsOfUnity n K →* ℂˣ)
    (p : InfinitePlace K) {f : G → ℂ} (hf : f ≠ 0) :
    C.gaussComplexTestVector ε p f ≠ 0 := by
  intro hz
  apply hf
  funext g
  have h := congrFun hz (J[p].symm (1, g))
  simpa only [gaussComplexTestVector, kpRankTwoGaussComplexCoverSection, MulEquiv.apply_symm_apply,
    map_one, Units.val_one, one_mul, Pi.zero_apply] using h

set_option maxHeartbeats 600000 in
/-- The left torus law for the complex factors, using the shifted inducing character. -/
theorem gaussComplexTestVector_mul_torus
    (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ) (ε : rootsOfUnity n K →* ℂˣ)
    (hε : ∀ (a : rootsOfUnity n K)
      (ha : inl (D).cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S), ωStar ⟨_, ha⟩ = ε a)
    (ω₀ : kpPowerCenterPreimage D 0 →* ℂˣ) (ν : P)
    (hle : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S)
    (hω : ∀ m : kpPowerCenterPreimage D 0, ωStar ⟨m, hle m.2⟩ = kpEisensteinTwist D 0 ν ω₀ m)
    (p : InfinitePlace K) (k : Fin 2 → ℤ) (e : P)
    (hdiag : ∀ d : Fin 2 → ℂˣ, (ω₀ (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k i) (e i) (d i))
    {f : G → ℂ} (hf : f ∈ principalSeries ℂ 2 (kpComplexCharacterFamily k (e + ν)))
    (m : kpRankTwoWhittakerLocalTorus D S (.inr p)) (g : E[p]) :
    C.gaussComplexTestVector ε p f (m * g) =
      (kpLocalSphericalCharacter D (kpRankTwoWhittakerLocalTorus D S) hB ωStar (.inr p) m : ℂ) *
        C.gaussComplexTestVector ε p f g := by
  obtain ⟨t, _, ht⟩ := (mem_localTorus_iff D S (.inr p) m).mp m.property
  let tComplex : Fin 2 → p.Completionˣ := t
  let d : Fin 2 → ℂˣ := fun i => Units.map ec[p].toMonoidHom (tComplex i)
  have hm : (J[p] m).2 = diagonalUnits d := by
    rw [C.gaussComplexCoverEquiv_snd (IsTotallyComplex.isComplex p), ht]
    apply Units.ext
    ext i j
    change ec[p] (Matrix.diagonal (fun l => (tComplex l).val) i j) =
      Matrix.diagonal (fun l => (d l : ℂ)) i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      rfl
    · simp only [Matrix.diagonal_apply_ne _ hij, map_zero]
  rw [← weight_of_mem D S hB ωStar m.property,
    kpRankTwoGaussComplexWeight_eq D S hB ωStar C.gaussComplexSplitting
      C.gaussComplexSplitting_projection ε hε ω₀ ν hle hω p J[p]
      (C.gaussComplexCoverEquiv_inl (IsTotallyComplex.isComplex p))
      (C.gaussComplexCoverEquiv_apply_splitting p) k e hdiag m d hm]
  have htor := hf.2 d 1 (J[p] g).2
  simp only [Subgroup.coe_one, mul_one] at htor
  simp only [gaussComplexTestVector, kpRankTwoGaussComplexCoverSection, map_mul, Prod.fst_mul,
    Prod.snd_mul, Units.val_mul, hm, htor]
  ring

/-- The complex factors are invariant under the canonical local upper lift. -/
theorem gaussComplexTestVector_mul_upper (ε : rootsOfUnity n K →* ℂˣ)
    (p : InfinitePlace K) {χ : ℕ → ℂˣ → ℂ} {f : G → ℂ} (hf : f ∈ principalSeries ℂ 2 χ)
    (b : upperUnipotent 2 p.Completion) (g : E[p]) :
    C.gaussComplexTestVector ε p f (kpLocalUpperUnipotentLift D coefficient_pow (.inr p) b * g) =
      C.gaussComplexTestVector ε p f g := by
  obtain ⟨x, hx⟩ := C.exists_localUpper_eq_kpLocalUpperUnipotentLift (.inr p) b
  have h := C.gaussComplexCoverEquiv_upper p (localUpper D (.inr p))
    (fun z => C.projection_gaussLocalUpper (.inr p) (Multiplicative.ofAdd z)) (Multiplicative.toAdd x)
  change J[p] (localUpper D (.inr p) x) = _ at h
  let u : upperUnipotent 2 ℂ :=
    upperTransvectionHom (show (0 : Fin 2) < 1 from Fin.zero_lt_one)
      (Multiplicative.ofAdd (ec[p] (Multiplicative.toAdd x)))
  have hu : (u : G) = transvectionUnit 0 1 (by decide)
      (ec[p] (Multiplicative.toAdd x)) := rfl
  have hdiag : diagonalUnits (1 : Fin 2 → ℂˣ) = 1 := by
    apply Units.ext
    simp [diagonalUnits]
  have h1 := hf.2 1 (1 : upperUnipotent 2 ℂ) (J[p] g).2
  rw [hdiag, Subgroup.coe_one, mul_one, one_mul] at h1
  have hup := hf.2 1 u (J[p] g).2
  rw [hdiag, one_mul, ← h1] at hup
  simp only [gaussComplexTestVector, kpRankTwoGaussComplexCoverSection, ← hx, map_mul, h,
    Prod.fst_mul, Prod.snd_mul, one_mul, ← hu, hup]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- Near the identity the projection identifies the split local factor with the
corresponding infinite component. This gives a smooth slice of the section. -/
theorem gaussComplexTestVector_hasSmoothSlice
    (ε : rootsOfUnity n K →* ℂˣ) (p : InfinitePlace K) {f : G → ℂ}
    (hf : ContMDiff (matrixModel ℂ 2) 𝓘(ℝ, ℂ) ∞ f) (g : E[p]) :
    letI := C.localTopology
    ∃ h ∈ ArchimedeanGL.smoothFunctions K 2, ∀ᶠ y in nhds (1 : E[p]),
      ∀ x : InfiniteAdelicGL K 2,
        projection ((D).localCocycle (.inr p)) y = Matrix.GeneralLinearGroup.map
          (kpInfiniteAdeleEval p) x →
        C.gaussComplexTestVector ε p f (g * y) = h x := by
  let _ := C.localTopology
  let Pp := ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex p)
  let ev := ec[p].toRingHom.comp (kpInfiniteAdeleEval p)
  have hec : Continuous ec[p] := Pp.isometry_ringEquiv.continuous
  have hev : Continuous ev := hec.comp (continuous_kpInfiniteAdeleEval p)
  let evG : InfiniteAdelicGL K 2 →* G := Matrix.GeneralLinearGroup.map ev
  let h (x : InfiniteAdelicGL K 2) : ℂ := (ε (J[p] g).1 : ℂ) * f ((J[p] g).2 * evG x)
  refine ⟨h, ?_, ?_⟩
  · let : CompleteSpace (ArchimedeanMatrix K 2) :=
      inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
    have : LocallyCompactSpace (ArchimedeanMatrix K 2) :=
      inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
    let Ev := evG.comp (archimedeanGLCoordinates K 2).symm.toMulEquiv.toMonoidHom
    have hEv : Continuous Ev :=
      (Continuous.generalLinearGroup_map hev).comp (archimedeanGLCoordinates K 2).symm.continuous
    let : MeasurableSpace (ArchimedeanGL K 2) := borel _
    have : BorelSpace (ArchimedeanGL K 2) := ⟨rfl⟩
    have : LocallyCompactSpace (ArchimedeanGL K 2) :=
      (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K 2)).locallyCompactSpace
    have hEs := LinearLieGroup.finiteDimensionalUnitHomSmooth (ArchimedeanMatrix K 2)
      (ArchimedeanGL K 2) (Matrix (Fin 2) (Fin 2) ℂ) Measure.haar Ev hEv
    have hs := hf.comp (contMDiff_const.mul hEs : ContMDiff _ (matrixModel ℂ 2) ∞
      fun z => (J[p] g).2 * Ev z)
    let c := ((ε (J[p] g).1 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    exact c.contDiff.contMDiff.comp hs
  · have hq := C.isLocalHomeomorph_projection (.inr p)
    have hj : Continuous fun y : E[p] => (J[p] y).2 := by
      change Continuous (fun y : E[p] => Q[p] (projection ((D).localCocycle (.inr p)) y))
      apply Continuous.comp _ hq.continuous
      apply Units.continuous_map
      exact continuous_matrix fun i j => hec.comp ((continuous_apply j).comp (continuous_apply i))
    let t (y : E[p]) := C.gaussComplexSplitting p (J[p] y).2
    have ht : Continuous t := (C.isKPComplexPlaceSplitting_gaussComplexSplitting p).1.comp hj
    have ht₁ : t 1 = 1 := by simp [t]
    obtain ⟨U, hU, h₁, hInj⟩ := hq.isLocallyInjective (1 : E[p])
    filter_upwards [hU.mem_nhds h₁,
      (ht.tendsto' 1 1 ht₁).eventually (hU.mem_nhds h₁)] with y hy hty
    have hyt : y = t y := by
      apply hInj hy hty
      apply Q[p].injective
      rw [C.gaussComplexSplitting_projection]
      rfl
    have hfirst : (J[p] y).1 = 1 :=
      congrArg Prod.fst ((congrArg J[p] hyt).trans
        (C.gaussComplexCoverEquiv_apply_splitting p (J[p] y).2))
    intro x hxy
    have hsecond : (J[p] y).2 = evG x :=
      (congrArg Q[p] hxy).trans (Units.ext rfl)
    simp only [gaussComplexTestVector, kpRankTwoGaussComplexCoverSection, map_mul,
      Prod.fst_mul, Prod.snd_mul, hfirst, hsecond, mul_one, h]

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
