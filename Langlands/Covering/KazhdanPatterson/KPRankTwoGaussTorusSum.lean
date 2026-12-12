import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussTestTensor
import Langlands.Covering.KazhdanPatterson.KPRationalTorusSumPureTensor
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationSum

/-! # The rational torus sum of the rank-two Whittaker tensor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (IsTotallyComplex InfinitePlace)
open KTheory Filter WeilHilbertSymbol
open Langlands.Global Langlands.Global.Arithmetic.IdeleSUnits
open Langlands.Covering.GenuineAutomorphic
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open NormalizedTwoCocycle.Extension (projection)
open KPRankTwoGaussExpansion
open scoped Classical NumberField _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D v)
local notation "Pr" => kpNumberFieldAdelicProjection D
local notation "H" => kpRankTwoWhittakerAdelicTorus D S
local notation "T" => kpRankTwoWhittakerLocalTorus D S
local notation "HB" => C.gaussAdelicTorus_le_borel (S := S)
local notation "Q" => (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 C.rationalLift
local notation "L" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) 2

/-- The diagonal rational torus sum of a restricted tensor at cover parameter zero. -/
def gaussWhittakerTorusSum (F : ∀ v : V, E[v] → ℂ) : (D).cocycle.Extension → ℂ :=
  kpRationalTorusSum D 0 C.rationalLift ((D).restrictedTensor F)

set_option maxHeartbeats 900000 in
/-- Nonvanishing of the spherical factor above a rational diagonal times the integral level
forces the exponents of both rational entries to be multiples of `n`. -/
private theorem gaussTameTestVector_unitExponent_pow (ωStar : H →* ℂˣ)
    (v : FinitePlace K) (hvS : v ∉ S) (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (t : Fin 2 → Kˣ) {y : E[.inl v]}
    (hy : (diagonalMatrixUnits (placeCompletion K (.inl v))
      (fun i => Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom (t i)))⁻¹ *
        y.right ∈ L (.inl v))
    (hne : C.gaussTameTestVector HB ωStar v y ≠ 0) :
    ∀ i, ∃ z : Multiplicative ℤ, z ^ n = unitExponent K v (t i) := by
  let R := placeCompletion K (.inl v)
  let tLocal : Fin 2 → Rˣ := fun i => Units.map (algebraMap K R).toMonoidHom (t i)
  let k := (D).levelLift (.inl v) ⟨_, hy⟩
  let x := y * k⁻¹
  have hk : k ∈ (D).liftedLevel (.inl v) := ⟨_, rfl⟩
  have hx : projection ((D).localCocycle (.inl v)) x = diagonalMatrixUnits R tLocal := by
    change y.right * ((diagonalMatrixUnits R tLocal)⁻¹ * y.right)⁻¹ = _
    group
  have hxT : x ∈ kpLocalTorusPreimage D (.inl v) := ⟨tLocal, hx.symm⟩
  obtain ⟨m, hm, hmx⟩ := exists_inv_mul_mem_liftedLevel_of_kpLocalSphericalVector_ne_zero
    D coefficient_pow (.inl v) hv (localTorus_le_preimage D S (.inl v))
    (kpLocalSphericalCharacter D T HB ωStar (.inl v)) hxT hk
    (show C.gaussTameTestVector HB ωStar v (x * k) ≠ 0 by
      simpa only [x, inv_mul_cancel_right] using hne)
  obtain ⟨a, ha, hma⟩ := (mem_localTorus_iff D S (.inl v) m).mp hm
  have hp : projection ((D).localCocycle (.inl v)) (m⁻¹ * x) =
      diagonalMatrixUnits R (a⁻¹ * tLocal) := by
    rw [map_mul, map_inv, hx, hma, map_mul, map_inv]
  have hI := (((D).mem_liftedLevel_iff _ _).mp hmx).2
  change projection _ (m⁻¹ * x) ∈ L (.inl v) at hI
  rw [hp, adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup] at hI
  intro i
  let u := (a⁻¹ * tLocal) i
  have hu : kpLocalExponent v u = 1 := by
    apply kpLocalExponent_eq_one_of_mem
    · have h := hI.1 i i
      rwa [diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] at h
    · have h := hI.2 i i
      rwa [← map_inv, diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] at h
  have hlocal : kpLocalExponent v (tLocal i) = kpLocalExponent v (a i) := by
    have he : a i * u = tLocal i := by simp [u]
    rw [← he, map_mul, hu, mul_one]
  have ha' := (mem_coordinates_inl_of_not_mem (n := n) S hvS a).mp ha i
  rw [MonoidHom.mem_ker] at ha'
  change Multiplicative.ofAdd
      ((Multiplicative.toAdd (kpLocalExponent v (a i)) : ℤ) : ZMod n) = 1 at ha'
  have hdiv : (n : ℤ) ∣ Multiplicative.toAdd (kpLocalExponent v (a i)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Multiplicative.ofAdd.injective ha')
  obtain ⟨z, hz⟩ := hdiv
  refine ⟨Multiplicative.ofAdd z, ?_⟩
  rw [← kpLocalExponent_algebraMap, show Units.map (algebraMap K R).toMonoidHom (t i) = tLocal i from rfl, hlocal]
  apply Multiplicative.toAdd.injective
  simpa [nsmul_eq_mul] using hz.symm

set_option maxHeartbeats 1000000 in
/-- The valuations at the tame places bound the supporting rational classes near each point. -/
theorem gaussWhittakerTorusSum_locallyFinite
    {ε : rootsOfUnity n K →* ℂˣ} {ωStar : H →* ℂˣ}
    {F : ∀ v : V, E[v] → ℂ} (hF : (D).IsGenuineLocalFactors ε F)
    (htame : ∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (haway : ∀ v : FinitePlace K, v ∉ S → F (.inl v) = C.gaussTameTestVector HB ωStar v) :
    letI := C.localTopology
    letI := (D).adelicTopology
    ∀ g₀ : (D).cocycle.Extension,
      ∃ Q₀ : Set Q, Q₀.Finite ∧ ∀ᶠ g in 𝓝 g₀, ∀ t : Fin 2 → Kˣ,
        (D).restrictedTensor F (C.rationalLift (diagonalMatrixUnits K t) * g) ≠ 0 →
        (QuotientGroup.mk t : Q) ∈ Q₀ := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  have := (D).adelic_isTopologicalGroup C.isOpen_liftedLevel
  intro g₀
  let x₀ := (D).coverMap_surjective g₀ |>.choose
  have hx₀ : (D).coverMap x₀ = g₀ := (D).coverMap_surjective g₀ |>.choose_spec
  have hfin : {v : FinitePlace K | x₀ (.inl v) ∉ (D).liftedLevel (.inl v)}.Finite :=
    Set.Finite.preimage Sum.inl_injective.injOn (eventually_cofinite.mp x₀.eventually)
  let S₀ := S ∪ hfin.toFinset
  have hS (v : FinitePlace K) (hv : v ∉ S₀) : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
  have hx (v : FinitePlace K) (hv : v ∉ S₀) : x₀ (.inl v) ∈ (D).liftedLevel (.inl v) := by
    by_contra ht
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.mpr ht))
  have hcont : Continuous Pr :=
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D C.isOpen_liftedLevel
      C.isLocalHomeomorph_projection).continuous
  have hU : {g | AdelicGL.finite K 2 (Pr (g₀⁻¹ * g)) ∈
      FiniteAdelicGL.standardIntegral K 2} ∈ 𝓝 g₀ := by
    refine ((FiniteAdelicGL.standardIntegral K 2).isOpen.preimage
      ((AdelicGL.finite K 2).continuous.comp (hcont.comp (continuous_const.mul continuous_id)))).mem_nhds ?_
    change AdelicGL.finite K 2 (Pr (g₀⁻¹ * g₀)) ∈ FiniteAdelicGL.standardIntegral K 2
    simp only [inv_mul_cancel, map_one]
    exact (FiniteAdelicGL.standardIntegral K 2).one_mem
  have hle := torusScalarPowerSubgroup_le_kpRationalPowerCenterTorus hζ 0 C.hc C.ρ C.hJ
    C.split C.split_right C.projection_rationalLift
  refine ⟨QuotientGroup.map _ _ (MonoidHom.id _) hle ''
      (QuotientGroup.mk' (torusScalarPowerSubgroup (U := Kˣ) 0 n 2) ''
        {t : Fin 2 → Kˣ | (∀ i j, t i / t j ∈ powerSelmer K n S₀) ∧
          ∀ i, t i ^ ((2 : ℤ) - 1 + 2 * 2 * 0) ∈ powerSelmer K n S₀}),
    (finite_image_mk_torusScalarPowerSubgroup (NeZero.ne n) S₀ 0 2).image _, ?_⟩
  filter_upwards [hU] with g hg t ht
  have hlevel (v : FinitePlace K) (hv : v ∉ S₀) : kpAdelicGLEval 2 (.inl v) (Pr g) ∈ L (.inl v) := by
    have hsplit : kpAdelicGLEval 2 (.inl v) (Pr g) = kpAdelicGLEval 2 (.inl v) (Pr g₀) *
        kpAdelicGLEval 2 (.inl v) (Pr (g₀⁻¹ * g)) := by
      rw [← map_mul, ← map_mul, mul_inv_cancel_left]
    rw [hsplit]
    apply mul_mem
    · rw [← hx₀, kpAdelicGLEval_projection_coverMap]
      exact (((D).mem_liftedLevel_iff _ _).mp (hx v hv)).2
    · rw [kpAdelicGLEval_mem_adelicTameLinearLevel_iff v (htame v (hS v hv))]
      rw [FiniteAdelicGL.mem_standardIntegral] at hg
      exact ⟨fun i j => hg.1 i j v, fun i j => hg.2 i j v⟩
  obtain ⟨y, hy⟩ := (D).coverMap_surjective (C.rationalLift (diagonalMatrixUnits K t) * g)
  have hprod : ∏ᶠ v, F v (y v) ≠ 0 := by
    rw [← hF.restrictedTensor_coverMap, hy]
    exact ht
  have hsel (i : Fin 2) : t i ∈ powerSelmer K n S₀ := by
    rw [mem_powerSelmer_iff]
    intro v hv
    apply C.gaussTameTestVector_unitExponent_pow ωStar v (hS v hv) (htame v (hS v hv)) t (y := y (.inl v)) _ _ i
    · rw [← kpAdelicGLEval_projection_coverMap D y, hy, map_mul, C.projection_rationalLift,
        map_mul, kpAdelicGLEval_rational_diagonalMatrixUnits, inv_mul_cancel_left]
      exact hlevel v hv
    · rw [← haway v (hS v hv)]
      exact fun he => hprod (finprod_eq_zero _ _ he (hF.hasFiniteMulSupport y))
  refine ⟨QuotientGroup.mk t, ⟨t, ⟨fun i j => div_mem (hsel i) (hsel j), ?_⟩, rfl⟩, rfl⟩
  have hm : (2 : ℤ) - 1 + 2 * 2 * 0 = 1 := by norm_num
  simpa only [hm, zpow_one] using hsel

variable [IsTotallyComplex K]
  {ψ : AddChar (Adeles K) Circle} {X : K} {ε : rootsOfUnity n K →* ℂˣ}
  {χ : HeckeCharacter K} {σ : ℝ}

local notation "InductionData" => KPRankTwoGaussWhittakerInduction C S ψ X ε
  (fun v => localUpper D (Sum.inl v)) (fun v => C.gaussWeylLift (Sum.inl v)) χ σ

/-- Rational torus summation of the Whittaker tensor gives an Eisenstein section. -/
theorem gaussWhittakerTorusSum_mem_kpEisensteinSections (I : InductionData)
    {F : ∀ v : V, E[v] → ℂ} (hF : (D).IsGenuineLocalFactors ε F)
    (haway : ∀ v : FinitePlace K, v ∉ S → F (.inl v) = C.gaussTameTestVector HB I.omegaStar v)
    (hf : (D).restrictedTensor F ∈ (letI := C.localTopology; letI := (D).adelicTopology;
      borelInducedFunctions Pr C.gaussUnipotentFamily H HB I.omegaStar)) :
    letI := C.localTopology
    letI := C.localTopologicalGroup
    C.gaussWhittakerTorusSum F ∈ kpEisensteinSections D 0 C.rationalLift C.isOpen_liftedLevel
      C.isLocalHomeomorph_projection coefficient_pow C.projection_rationalLift I.omega := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  obtain ⟨hle, hStar⟩ := I.isExtension.1
  have hcent (m : (D).cocycle.Extension) (hm : m ∈ kpPowerCenterPreimage D 0)
      (t : Fin 2 → Kˣ) : m * C.rationalLift (diagonalMatrixUnits K t) =
      C.rationalLift (diagonalMatrixUnits K t) * m :=
    kpPowerCenterPreimage_commute_of_hcoeff hζ 0 C.hc C.ρ C.hJ C.split C.split_right C.hcoeff
      m hm _ (rational_mem_kpAdelicTorusPreimage D C.rationalLift C.projection_rationalLift t)
  exact tsum_rationalTorus_mem_kpEisensteinSections C.projection_rationalLift HB C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection coefficient_pow I.omega hle hStar hcent hf
    (C.gaussWhittakerTorusSum_locallyFinite hF I.levels.tameAway haway)

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
