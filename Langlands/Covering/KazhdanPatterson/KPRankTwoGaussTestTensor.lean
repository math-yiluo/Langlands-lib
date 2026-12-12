import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussComplexTestVector
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationVector

/-! # The adelic Whittaker test tensor for the Gauss sum comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (IsTotallyComplex InfinitePlace)
open KTheory Filter WeilHilbertSymbol
open Langlands.Global (Adeles FinitePlace FiniteCompletion HeckeCharacter)
open Langlands.Global.CompletionPadic GlobalClassFieldTheory.Reciprocity
open Langlands.Archimedean Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open Langlands.GeneralLinear (upperUnipotent)
open NormalizedTwoCocycle.Extension (inl projection)
open KPRankTwoGaussExpansion
open scoped Classical _root_.Topology ContDiff NumberField WithZero

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "V" => NumberFieldPlace K
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "P" => Fin 2 → ℂ
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D v)
local notation "L[" v "]" => RestrictedProductCocycleData.liftedLevel D v
local notation "O[" v "]" => kpNumberFieldIntegralRings (K := K) (Sum.inl v)
local notation "T" => kpRankTwoWhittakerLocalTorus D S
local notation "H" => kpRankTwoWhittakerAdelicTorus D S
local notation "HB" => C.gaussAdelicTorus_le_borel (S := S)
local notation "δ[" p "]" => kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
  (C.gaussComplexAdelicPlaceLift p) (C.gaussComplexAdelicPlaceLift_projection p)

/-- The finite places of the congruence level together with all infinite places. -/
def gaussWhittakerTensorPlaces (S : Finset (FinitePlace K)) : Finset (NumberFieldPlace K) :=
  S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (Finset.univ : Finset (InfinitePlace K)).map
    ⟨Sum.inr, Sum.inr_injective⟩

@[simp] theorem inl_mem_gaussWhittakerTensorPlaces (v : FinitePlace K) :
    (Sum.inl v : V) ∈ gaussWhittakerTensorPlaces S ↔ v ∈ S := by
  simp [gaussWhittakerTensorPlaces]

@[simp] theorem inr_mem_gaussWhittakerTensorPlaces (p : InfinitePlace K) :
    (Sum.inr p : V) ∈ gaussWhittakerTensorPlaces S := by
  simp [gaussWhittakerTensorPlaces]

private theorem isOpen_gaussLocalIdeal (v : FinitePlace K) (a : ℕ) :
    IsOpen (show Set O[v] from (kpRankTwoGaussLocalIdeal v a).carrier) := by
  let E := finitePlaceCompletionRingEquiv v
  have hE : Continuous fun x : O[v] => E x.val :=
    (finitePlaceCompletionContinuousMulEquiv v).continuous.comp continuous_subtype_val
  convert ((topologicalData v).isOpen_additiveLattice (-(a : ℤ))).preimage hE using 1
  ext x
  exact (Langlands.Global.Hecke.mem_additiveLattice_iff_valued v (E x.val) (-(a : ℤ))).symm

variable [IsTotallyComplex K]
  {ψ : AddChar (Adeles K) Circle} {X : K} {ε : rootsOfUnity n K →* ℂˣ}
  {χ : HeckeCharacter K} {σ : ℝ}

local notation "InductionData" => KPRankTwoGaussWhittakerInduction C S ψ X ε
  (fun v => localUpper D (Sum.inl v)) (fun v => C.gaussWeylLift (Sum.inl v)) χ σ

/-- Each finite Whittaker level is open in the local cover. -/
theorem isOpen_gaussWhittakerLocalLevel (I : InductionData) (v : FinitePlace K) :
    @IsOpen _ (C.localTopology (.inl v)) (KPRankTwoWhittakerLevels.localLevel D I.levels v : Set _) := by
  by_cases hv : v ∈ S
  · let w : {v : FinitePlace K // v ∈ S} := ⟨v, hv⟩
    let L := kpRankTwoWhittakerPrincipalCongruence v (I.levels.idealAt w)
    have hL : IsOpen (L : Set (Langlands.GeneralLinear 2 (placeCompletion K (.inl v)))) :=
      Langlands.Conductor.isOpen_principalCongruenceSubgroup O[v] 1 (I.levels.idealAt w)
        (isOpen_kpNumberFieldIntegralRings (.inl v))
        (by
          change IsOpen (I.levels.idealAt w).carrier
          rw [I.idealAt_eq w]
          exact isOpen_gaussLocalIdeal v (I.depth v))
    let B : OpenSubgroup (Langlands.GeneralLinear 2 (placeCompletion K (.inl v))) := ⟨L, hL⟩
    let cocycle := (D).localCocycle (.inl v)
    have he := kpFinitePlace_powerMapOpenAtOne (n := n) (r := 2) v
    have hk := cocycle.ker_projection_pow n coefficient_pow
    let E := LocalSplitData.ofPowerMapOpenAtOne he cocycle.ker_projection_le_center hk B
      (I.levels.splitAt w) (I.levels.projection_splitAt w)
    have ht : E.topology = C.localTopology (.inl v) :=
      (LocalSplitData.topology_eq_of_powerMapOpenAtOne he cocycle.ker_projection_le_center
        hk E (C.finitePlaceOpenSplitting v)).trans (C.finitePlaceOpenSplitting_topology v)
    rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_left hv, ← ht]
    exact @IsClopen.isOpen _ E.topology _ E.isClopen_range_lift
  · rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_right hv]
    exact C.isOpen_liftedLevel_of_tame v (I.levels.tameAway v hv)

set_option maxHeartbeats 1600000 in
/-- The restricted Whittaker tensor at the original inducing character. -/
theorem exists_gaussWhittakerTestTensor (I : InductionData)
    (k : InfinitePlace K → Fin 2 → ℤ) (e : InfinitePlace K → P)
    (hdiag : ∀ (p : InfinitePlace K) (d : Fin 2 → ℂˣ),
      (I.omega (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k p i) (e p i) (d i))
    (f : InfinitePlace K → G → ℂ)
    (hf : ∀ p, f p ∈ principalSeries ℂ 2 (kpComplexCharacterFamily (k p) (e p))) :
    letI := C.localTopology
    ∃ F : ∀ v : V, E[v] → ℂ,
      IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily I.levels
        (fun v => C.gaussWeylLift (.inl v.val)) F ∧
      (∀ p, F (.inr p) = C.gaussComplexTestVector ε p (f p)) ∧
      (∀ v : FinitePlace K, v ∉ S → F (.inl v) = C.gaussTameTestVector HB I.omegaStar v) ∧
      (D).IsGenuineLocalFactors ε F ∧
      (D).restrictedTensor F ∈ (letI := (D).adelicTopology;
        borelInducedFunctions (kpNumberFieldAdelicProjection D) C.gaussUnipotentFamily H HB I.omegaStar) ∧
      IsKPSphericalPureTensorOutside D (gaussWhittakerTensorPlaces S) ((D).restrictedTensor F) := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  have := (D).adelic_isTopologicalGroup C.isOpen_liftedLevel
  obtain ⟨F₀, htest₀, _, _, htor₀, hup₀⟩ :=
    C.exists_gaussWhittakerTestFamily HB I (fun p => C.gaussComplexTestVector ε p (f p))
  let F : ∀ v : V, E[v] → ℂ := Sum.rec
    (fun v => if v ∈ S then F₀ (.inl v) else C.gaussTameTestVector HB I.omegaStar v)
    (fun p => C.gaussComplexTestVector ε p (f p))
  have hS (v : FinitePlace K) (hv : v ∈ S) : F (.inl v) = F₀ (.inl v) := ite_eq_left hv
  have haway (v : FinitePlace K) (hv : v ∉ S) :
      F (.inl v) = C.gaussTameTestVector HB I.omegaStar v := ite_eq_right hv
  have hlaws (v : FinitePlace K) (hv : v ∉ S) :
      let f := F (.inl v)
      IsRightInvariantUnder (KPRankTwoWhittakerLevels.localLevel D I.levels v) f ∧ f 1 = 1 ∧
      (∀ (m : T (.inl v)) g, f (m * g) =
        (kpLocalSphericalCharacter D T HB I.omegaStar (.inl v) m : ℂ) * f g) ∧
      ∀ (b : upperUnipotent 2 (placeCompletion K (.inl v))) g,
        f (kpLocalUpperUnipotentLift D coefficient_pow (.inl v) b * g) = f g := by
    rw [haway v hv]
    let localChar := kpLocalSphericalCharacter D T HB I.omegaStar (.inl v)
    have hχ (m : T (.inl v)) (hm : (m : E[.inl v]) ∈ L[.inl v]) : localChar m = 1 := by
      apply Units.ext
      exact (weight_of_mem D S HB I.omegaStar m.property).symm.trans
        (weight_eq_one_of_mem_liftedLevel D S HB I.omegaStar I.levels I.isExtension.2 hv hm m.property)
    have hT := localTorus_le_preimage D S (.inl v)
    have hmul := kpLocalSphericalVector_mul D coefficient_pow (.inl v) localChar
      (I.levels.tameAway v hv) hT hχ
    refine ⟨?_, kpLocalSphericalVector_one D coefficient_pow (.inl v) localChar
      (I.levels.tameAway v hv) hT hχ, ?_, ?_⟩
    · intro y hy g
      rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_right hv] at hy
      simpa only [gaussTameTestVector, localChar, Subgroup.coe_one, Subgroup.coe_mk, one_mul,
        map_one, Units.val_one] using hmul 1 1 ⟨y, hy⟩ g
    · intro m g
      simpa only [gaussTameTestVector, localChar, Subgroup.coe_one, mul_one] using hmul m 1 1 g
    · intro b g
      let y := kpLocalUpperUnipotentLift D coefficient_pow (.inl v) b
      have hy : y ∈ kpLocalLiftedUnipotent D coefficient_pow (.inl v) := ⟨b, rfl⟩
      simpa only [gaussTameTestVector, localChar, y, Subgroup.coe_one, Subgroup.coe_mk, mul_one,
        one_mul, map_one, Units.val_one] using hmul 1 ⟨y, hy⟩ 1 g
  have htest : IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily I.levels
      (fun v => C.gaussWeylLift (.inl v.val)) F := by
    refine ⟨?_, fun v hv => (hlaws v hv).2.1, ?_⟩
    · intro v
      by_cases hv : v ∈ S
      · rw [hS v hv]
        exact htest₀.1 v
      · exact (hlaws v hv).1
    · intro v
      simpa only [hS v.val v.property] using htest₀.2.2 v
  obtain ⟨hle, hcont, hrest, _⟩ := I.isExtension.1
  have hε (a : rootsOfUnity n K) (ha : inl (D).cocycle a ∈ H) :
      I.omegaStar ⟨_, ha⟩ = ε a :=
    (hrest ⟨_, inl_mem_kpPowerCenterPreimage D 0 a⟩).trans (I.isWhittakerCharacter.2.1.2.1 a)
  have htor : ∀ v (m : T v) g, F v (m * g) =
      (kpLocalSphericalCharacter D T HB I.omegaStar v m : ℂ) * F v g := by
    rintro (v | p) m g
    · by_cases hv : v ∈ S
      · rw [hS v hv]
        exact htor₀ v m g
      · exact (hlaws v hv).2.2.1 m g
    · have hrest₀ (m : kpPowerCenterPreimage D 0) :
          I.omegaStar ⟨m, hle m.2⟩ = kpEisensteinTwist D 0 0 I.omega m := by
        apply Units.ext
        rw [kpEisensteinTwist_apply, borelHeightCharacter_zero, mul_one, hrest]
      exact C.gaussComplexTestVector_mul_torus HB I.omegaStar ε hε I.omega 0 hle hrest₀
        p (k p) (e p) (hdiag p) (by simpa only [add_zero] using hf p) m g
  have hup : ∀ v (b : upperUnipotent 2 (placeCompletion K v)) g,
      F v (kpLocalUpperUnipotentLift D coefficient_pow v b * g) = F v g := by
    rintro (v | p) b g
    · by_cases hv : v ∈ S
      · rw [hS v hv]
        exact hup₀ v b g
      · exact (hlaws v hv).2.2.2 b g
    · exact C.gaussComplexTestVector_mul_upper ε p (hf p) b g
  have hright : ∀ v ∉ gaussWhittakerTensorPlaces S, ∀ g, ∀ y ∈ L[v], F v (g * y) = F v g := by
    rintro (v | p) hv g y hy
    · have hv' : v ∉ S := by simpa using hv
      exact htest.1 v y (by simpa only [KPRankTwoWhittakerLevels.localLevel, dite_eq_right hv'] using hy) g
    · exact (hv (inr_mem_gaussWhittakerTensorPlaces p)).elim
  have hone : ∀ v ∉ gaussWhittakerTensorPlaces S, ∀ y ∈ L[v], F v y = 1 := by
    rintro (v | p) hv y hy
    · simpa only [one_mul, htest.2.1 v (by simpa using hv)] using hright (.inl v) hv 1 y hy
    · exact (hv (inr_mem_gaussWhittakerTensorPlaces p)).elim
  have hcofinite : ∀ᶠ v in cofinite, v ∉ gaussWhittakerTensorPlaces S :=
    (gaussWhittakerTensorPlaces S).finite_toSet.compl_mem_cofinite
  have hF : (D).IsGenuineLocalFactors ε F := by
    refine ⟨?_, hcofinite.mono hone⟩
    intro v a g
    let m : T v := ⟨inl ((D).localCocycle v) a, inl_mem_localTorus D S v a⟩
    have hε' (a : rootsOfUnity n K) (t : H) (ht : (t : (D).cocycle.Extension) = inl (D).cocycle a) :
        I.omegaStar t = ε a := by
      obtain ⟨x, hx⟩ := t
      change x = _ at ht
      subst x
      exact hε a hx
    change F v ((m : E[v]) * g) = _
    have hchar : kpLocalSphericalCharacter D T HB I.omegaStar v m = ε a :=
      kpLocalSphericalCharacter_inl (hB := HB) hε' v a (inl_mem_localTorus D S v a)
    rw [htor v m g, hchar]
  have hsmooth := IsGenuineLocalFactors.isArchimedeanSmooth_restrictedTensor D
    C.isOpen_liftedLevel hF C.isLocalHomeomorph_projection
    (fun p g => C.gaussComplexTestVector_hasSmoothSlice ε p (hf p).1 g)
  have hNex : ∀ v, ∃ N : Set E[v], IsOpen N ∧ (1 : E[v]) ∈ N ∧
      (v ∉ gaussWhittakerTensorPlaces S → N = (L[v] : Set E[v])) ∧
      ∀ g, ∀ y ∈ N, (∀ p : InfinitePlace K, v = .inr p → y.right = 1) → F v (g * y) = F v g := by
    rintro (v | p)
    · let B := KPRankTwoWhittakerLevels.localLevel D I.levels v
      refine ⟨B, C.isOpen_gaussWhittakerLocalLevel I v, B.one_mem, ?_, ?_⟩
      · intro hv
        change (KPRankTwoWhittakerLevels.localLevel D I.levels v : Set E[.inl v]) = _
        rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_right (by simpa using hv)]
      · exact fun g y hy _ => htest.1 v y hy g
    · obtain ⟨N, hNo, hN₁, hN⟩ := exists_isOpen_eq_one_of_right_eq_one D
        C.isLocalHomeomorph_projection (.inr p)
      refine ⟨N, hNo, hN₁, fun h => (h (inr_mem_gaussWhittakerTensorPlaces p)).elim, ?_⟩
      intro g y hy hp
      rw [hN y hy (hp p rfl), mul_one]
  choose N hNo hN₁ hN hinv using hNex
  have hlevel := IsGenuineLocalFactors.hasFiniteLevel_restrictedTensor D C.isOpen_liftedLevel hF
    N hNo hN₁ (hcofinite.mono fun v hv => (hN v hv).ge) hinv
  refine ⟨F, htest, fun _ => rfl, haway, hF, ?_, ⟨⟨F, hone, hF.restrictedTensor_coverMap⟩, ?_⟩⟩
  · refine ⟨continuous_of_archimedeanSmooth_of_hasFiniteLevel
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D C.isOpen_liftedLevel
        C.isLocalHomeomorph_projection) hsmooth hlevel, hsmooth, hlevel, ?_, ?_⟩
    · exact IsGenuineLocalFactors.restrictedTensor_kpAdelicLocalProduct_mul D T HB I.omegaStar hF
        (kpAdelicLocalProduct_le_kpAdelicTorusPreimage D T (localTorus_le_preimage D S)) hcont htor
    · intro a b h X g
      exact IsGenuineLocalFactors.restrictedTensor_unipotentLift_mul D coefficient_pow hF hup
        C.gaussUnipotentFamily h X g
  · exact IsGenuineLocalFactors.restrictedTensor_mul_mem_liftedLevelAway D hF _ hright

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
