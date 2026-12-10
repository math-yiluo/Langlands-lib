import Langlands.Covering.KazhdanPatterson.KPSimpleRootArchimedeanProfiles
import Langlands.Representation.NormalizedIntertwining.Archimedean.KPWeightedRootChartTranslation

/-! # Weighted product charts for an adelic simple reflection -/

noncomputable section

open Filter Matrix MeasureTheory NumberField Set
open Langlands.Archimedean (complexGLTwoWeyl)
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Geometry.Building.GeneralLinearParahoric (coe_transvectionUnit)
open Langlands.Global.PrimitiveAdelicHeight (standardCompact)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K]

local notation "Places" => ArchimedeanPlaceIndex K
local notation "Scalars" => archimedeanPlaceScalar K
local notation "W" => ℝ × ℝ

/-- Give both kinds of compact place charts the same coordinate space. -/
def kpRankOneChartCoordinate : (v : Places) → Scalars v → W
  | .inl _, x => (cotangentAngle x, 0)
  | .inr _, z => polarMellinAngleCoordinates z

/-- Use the cotangent weight at a real place and the polar weight at a complex place. -/
def kpRankOneChartWeight : (v : Places) → ℂ → Scalars v → ℂ
  | .inl _, u, x => cotangentMellinWeight u x
  | .inr _, u, z => polarMellinWeight u z

variable [NumberField K] {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

local notation "V" => KTheory.NumberFieldPlace K
local notation "S" => kpArchimedeanPlaces K
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "coords" => archimedeanGLCoordinates K r
local notation "include∞" => AdelicGL.ofInfinite K r
local notation "pr∞" => AdelicGL.infinite K r

/-- Read the rank-one Mellin parameter from the positive-coroot exponent. -/
def kpRankOneChartParameter (e : Fin 2 ↪ Fin r) :
    Places → ℂ → (Fin r → ℂ) → ℂ
  | .inl w, β, ν => kpRealRankOneParameter w e β ν
  | .inr w, β, ν => kpComplexRankOneParameter w e β ν

/-- Multiply the place chart values in the reverse of the restriction order. -/
def kpArchimedeanChartProduct (B : Places → W → E) (y : Places → W) : E :=
  ((Finset.univ.toList : List Places).reverse.map (fun v => B v (y v))).prod

private theorem glCoordinateEmbedding_permutation {R : Type*} [CommRing R] {m : ℕ}
    (e : Fin m ↪ Fin r) (s : Equiv.Perm (Fin m)) :
    glCoordinateEmbedding e (permutation m R s) =
      permutation r R (coordinatePermutationEmbedding e s) := by
  apply Units.ext
  ext i j
  obtain ⟨i, rfl⟩ := (coordinateSumEquiv e).surjective i
  obtain ⟨j, rfl⟩ := (coordinateSumEquiv e).surjective j
  change (coordinateMatrixEmbedding e (permutation m R s).val) _ _ =
    (permutation r R (coordinatePermutationEmbedding e s)) _ _
  have he (a b : Fin m ⊕ ((range e)ᶜ : Set (Fin r))) :
      coordinateMatrixEmbedding e (permutation m R s).val (coordinateSumEquiv e a)
          (coordinateSumEquiv e b) = fromBlocks (permutation m R s).val 0 0 1 a b := by
    change (fromBlocks (permutation m R s).val 0 0 1).reindex (coordinateSumEquiv e)
      (coordinateSumEquiv e) _ _ = _
    simp
  rw [he, permutation_entry]
  rcases i with i | i <;> rcases j with j | j
  · rw [fromBlocks_apply₁₁, permutation_entry]
    simp
  · have hne : j.val ≠ e i := fun h => j.property ⟨i, h.symm⟩
    simp [coordinatePermutationEmbedding_apply_outside e s j.property, hne]
  · have hne : e (s j) ≠ i.val := fun h => i.property ⟨s j, h⟩
    simp [hne]
  · simp [coordinatePermutationEmbedding_apply_outside e s j.property, Matrix.one_apply,
      Subtype.ext_iff, eq_comm]

private theorem angleWeyl_eq_permutation : angleWeyl = permutation 2 ℝ (Equiv.swap 0 1) := by
  apply Units.ext
  ext i j
  rw [angleWeyl_val, permutation_entry]
  fin_cases i <;> fin_cases j <;> simp

private theorem complexGLTwoWeyl_eq_permutation :
    complexGLTwoWeyl = permutation 2 ℂ (Equiv.swap 0 1) := by
  apply Units.ext
  ext i j
  change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j = _
  rw [permutation_entry]
  fin_cases i <;> fin_cases j <;> simp

private theorem flat_eval_list_prod {G : Type*} [Group G] {ι : Type*}
    (f : G → ℂ) (F B : ι → G) (w : ι → ℂ) (l : List ι) (hl : l.Nodup)
    (hcomm : ∀ i j, i ≠ j → Commute (B i) (F j))
    (hkernel : ∀ i g, f (F i * g) = w i * f (B i * g)) (g : G) :
    f ((l.map F).prod * g) = (l.map w).prod * f ((l.reverse.map B).prod * g) := by
  induction l generalizing g with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hc : Commute (B i) (l.map F).prod := by
      apply Commute.list_prod_right
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      exact hcomm i j (fun h => hi (h.symm ▸ hj))
    rw [List.map_cons, List.prod_cons, mul_assoc, hkernel, ← mul_assoc, hc.eq, mul_assoc,
      ih hl, ← mul_assoc, List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [mul_assoc]

variable {k k' : Fin r} (hk : k.val + 1 = k'.val) (hA : ∀ a : A, a ^ n = 1)

local notation "s" => simpleReflection k k'

/-- Embed the two consecutive coordinates defining the simple reflection. -/
def kpSimpleRootEmbedding : Fin 2 ↪ Fin r :=
  intervalCoordinateEmbedding k.val (by have := k'.isLt; omega)

local notation "e" => kpSimpleRootEmbedding hk

private theorem kpSimpleRootEmbedding_zero : e 0 = k := Fin.ext (Nat.add_zero _)

private theorem kpSimpleRootEmbedding_one : e 1 = k' := Fin.ext hk

private theorem kpSimpleRootEmbedding_lt : e 0 < e 1 :=
  intervalCoordinateEmbedding_strictMono _ _ (by decide)

private theorem kpSimpleRootEmbedding_transvection (hkk' : k ≠ k') (x : Adeles K) :
    kpAdelicTransvectionLift D (kpSimpleRootEmbedding_lt hk).ne x =
      kpAdelicTransvectionLift D hkk' x := by
  unfold kpAdelicTransvectionLift
  apply congrArg (kpAdelicPowerOfLift D)
  apply Units.ext
  simp only [coe_transvectionUnit, kpSimpleRootEmbedding_zero, kpSimpleRootEmbedding_one]

private theorem embedding_permutation_swap {R : Type*} [CommRing R] :
    glCoordinateEmbedding e (permutation 2 R (Equiv.swap 0 1)) = permutation r R s⁻¹ := by
  rw [glCoordinateEmbedding_permutation, coordinatePermutationEmbedding_swap,
    kpSimpleRootEmbedding_zero, kpSimpleRootEmbedding_one]
  exact congrArg (permutation r R) (Equiv.swap_inv k k').symm

variable [MeasurableSpace (InfiniteAdeles K)] [BorelSpace (InfiniteAdeles K)]

private def singletonArgument (a : D.RestrictedLocalCovers) (t : ∀ v : Places, Scalars v)
    (v : Places) : E :=
  D.coverMap (D.restrictIn {Sum.inr (kpInfinitePlaceOfIndex v)}
    (a * kpIntertwiningUnipotentFamily D hA s
      (fun _ => ((infiniteAdelePlaceCoordinates K).symm t, 0))))

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
/-- Each real or complex factor admits a compact chart supported at its own place.
The chart works in the flat kernel with every right translate. -/
private theorem exists_placeChart
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (χ : M →* ℂˣ) (hχ : letI := D.adelicTopology; Continuous χ)
    (η : Ideles K →* M) (hη : ∀ a, η a = kpAdelicPowerCoroot D c
      ((e).injective.ne (one_ne_zero : (1 : Fin 2) ≠ 0)) a)
    (a : D.RestrictedLocalCovers) (ha : p (D.coverMap a) = permutation r (Adeles K) s⁻¹)
    (v : Places) :
    letI := D.adelicTopology
    ∃ (β : ℂ) (B : C(W, E)),
      (∀ y, AdelicGL.finite K r (p (B y)) = 1) ∧
      ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ArchimedeanMatrix K r) ∞ (fun y => coords (pr∞ (p (B y)))) ∧
      (∀ y q, q ≠ Sum.inr (kpInfinitePlaceOfIndex v) → kpAdelicGLEval r q (p (B y)) = 1) ∧
      (∀ x, p (B (kpRankOneChartCoordinate v x)) ∈ standardCompact K r) ∧
      ∀ {φ : E → ℂ}, Continuous φ → IsBorelInducedLaw p U M hM χ φ →
        ∀ (ν : Fin r → ℂ) (t : ∀ i : Places, Scalars i) (g : E),
          flatBorelFamily p φ ν (singletonArgument D hA (k := k) (k' := k') a t v * g) =
            kpRankOneChartWeight v (kpRankOneChartParameter e v β ν) (t v) *
              flatBorelFamily p φ ν (B (kpRankOneChartCoordinate v (t v)) * g) := by
  let _ := D.adelicTopology
  have hkk' : k ≠ k' := by
    have h := kpSimpleRootEmbedding_lt hk
    rw [kpSimpleRootEmbedding_zero, kpSimpleRootEmbedding_one] at h
    exact h.ne
  cases v with
  | inl w =>
    let P := ArchimedeanPlaceModel.ofIsReal w.property
    let L := kpInfinitePlaceWeylLift D a P.place
    have hL : p L = realPlaceRankOne w e angleWeyl := by
      rw [projection_kpInfinitePlaceWeylLift D P a s ha, angleWeyl_eq_permutation]
      exact congrArg (P.inclusion r) (embedding_permutation_swap hk).symm
    obtain ⟨β, hβ⟩ := exists_kpPlacePositiveCoroot_character_eq_cpow P
      ((e).injective.ne (one_ne_zero : (1 : Fin 2) ≠ 0)) D c hOpen hπ hA χ hχ η hη
    obtain ⟨B, hB, hC, hker⟩ := exists_kpRealRankOneTranslatedWeightedChart D c hOpen hπ w e
      hA (kpSimpleRootEmbedding_lt hk) U L hL χ β hβ
    refine ⟨β, B.comp ⟨Prod.fst, continuous_fst⟩, ?_, ?_, ?_, fun x => hC (cotangentAngle x), ?_⟩
    · intro y
      exact (congrArg (AdelicGL.finite K r) (hB y.1)).trans (AdelicGL.finite_ofInfinite K r _)
    · have hproj : (fun y : W => coords (pr∞ (p (B y.1)))) =
          fun y => realPlaceAngleCompact w e y.1 := by
        funext y
        rw [hB, AdelicGL.infinite_ofInfinite]
        exact (coords).apply_symm_apply _
      change ContMDiff _ _ _ (fun y : W => coords (pr∞ (p (B y.1))))
      rw [hproj]
      exact (contMDiff_realPlaceAngleCompact w e).comp contDiff_fst.contMDiff
    · intro y q hq
      change kpAdelicGLEval r q (p (B y.1)) = 1
      rw [hB]
      exact kpAdelicGLEval_inclusion_of_ne P _ q hq
    · intro φ hφ hLaw ν t g
      have hs : singletonArgument D hA (k := k) (k' := k') a t (.inl w) =
          L * kpAdelicTransvectionLift D (kpSimpleRootEmbedding_lt hk).ne
            (P.rootAdele (t (.inl w))) := by
        have hcoord : P.ringEquiv ((infiniteAdelePlaceCoordinates K).symm t P.place) =
            t (.inl w) := by
          change (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal w.property)
            ((infiniteAdelePlaceCoordinates K).symm t w.val) = _
          rw [infiniteAdelePlaceCoordinates_symm_real, RingEquiv.apply_symm_apply]
        have h := coverMap_restrictIn_simpleRoot_argument D P hk hA hOpen hπ σ hσ a
          (fun _ => (infiniteAdelePlaceCoordinates K).symm t) hkk'
        rw [hcoord, ← kpSimpleRootEmbedding_transvection D hk hkk'] at h
        exact h
      rw [hs]
      exact hker hφ hLaw g ν (t (.inl w))
  | inr w =>
    let P := ArchimedeanPlaceModel.ofIsComplex w.property
    let L := kpInfinitePlaceWeylLift D a P.place
    have hL : p L = complexPlaceRankOne w e complexGLTwoWeyl := by
      rw [projection_kpInfinitePlaceWeylLift D P a s ha, complexGLTwoWeyl_eq_permutation]
      exact congrArg (P.inclusion r) (embedding_permutation_swap hk).symm
    obtain ⟨β, hβ⟩ := exists_kpPlacePositiveCoroot_character_eq_cpow P
      ((e).injective.ne (one_ne_zero : (1 : Fin 2) ≠ 0)) D c hOpen hπ hA χ hχ η hη
    obtain ⟨B, hB, hC, hker⟩ := exists_kpComplexRankOneTranslatedWeightedChart D c hOpen hπ w e
      hA (kpSimpleRootEmbedding_lt hk) U L hL χ β hβ
    refine ⟨β, B, ?_, ?_, ?_, fun z => hC (polarMellinCoordinates z), ?_⟩
    · intro y
      rw [hB, AdelicGL.finite_ofInfinite]
    · have hproj : (fun y : W => coords (pr∞ (p (B y)))) = complexPlaceSignedPolarAngleCompact w e := by
        funext y
        rw [hB, AdelicGL.infinite_ofInfinite]
        exact (coords).apply_symm_apply _
      rw [hproj]
      exact contMDiff_complexPlaceSignedPolarAngleCompact w e
    · intro y q hq
      rw [hB, complexPlaceSignedPolarAngleCompact, map_mul, map_mul, map_mul]
      change kpAdelicGLEval r q (P.inclusion r _) * kpAdelicGLEval r q (P.inclusion r _) = 1
      rw [kpAdelicGLEval_inclusion_of_ne P _ q hq, kpAdelicGLEval_inclusion_of_ne P _ q hq, mul_one]
    · intro φ hφ hLaw ν t g
      have hs : singletonArgument D hA (k := k) (k' := k') a t (.inr w) =
          L * kpAdelicTransvectionLift D (kpSimpleRootEmbedding_lt hk).ne
            (P.rootAdele (t (.inr w))) := by
        have hcoord : P.ringEquiv ((infiniteAdelePlaceCoordinates K).symm t P.place) =
            t (.inr w) := by
          change (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex w.property)
            ((infiniteAdelePlaceCoordinates K).symm t w.val) = _
          rw [infiniteAdelePlaceCoordinates_symm_complex, RingEquiv.apply_symm_apply]
        have h := coverMap_restrictIn_simpleRoot_argument D P hk hA hOpen hπ σ hσ a
          (fun _ => (infiniteAdelePlaceCoordinates K).symm t) hkk'
        rw [hcoord, ← kpSimpleRootEmbedding_transvection D hk hkk'] at h
        exact h
      rw [hs]
      exact hker hφ hLaw g ν (t (.inr w))

include hOpen hπ in
/-- The archimedean kernel of an adjacent reflection in mixed scalar coordinates
is a product of scalar weights times a single translated compact amplitude. -/
theorem exists_kpSimpleRootArchimedeanCharts
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (χ : M →* ℂˣ) (hχ : letI := D.adelicTopology; Continuous χ)
    (η : Ideles K →* M) (hη : ∀ a, η a = kpAdelicPowerCoroot D c
      ((e).injective.ne (one_ne_zero : (1 : Fin 2) ≠ 0)) a)
    (a : D.RestrictedLocalCovers) (ha : p (D.coverMap a) = permutation r (Adeles K) s⁻¹) :
    letI := D.adelicTopology
    ∃ (β : Places → ℂ) (B : Places → C(W, E)),
      (∀ v y, AdelicGL.finite K r (p (B v y)) = 1) ∧
      (∀ v, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ArchimedeanMatrix K r) ∞ (fun y => coords (pr∞ (p (B v y))))) ∧
      (∀ v x, p (B v (kpRankOneChartCoordinate v x)) ∈ standardCompact K r) ∧
      ∀ {φ : E → ℂ}, Continuous φ → IsBorelInducedLaw p U M hM χ φ →
        ∀ (ν : Fin r → ℂ) (t : ∀ v : Places, Scalars v) (b : D.RestrictedLocalCovers) (g : E),
          flatBorelFamily p φ ν
            ((kpArchimedeanIntertwiningArgument D hA s a b
              (fun _ => (infiniteAdelePlaceCoordinates K).symm t)).val * g) =
            (∏ v, kpRankOneChartWeight v (kpRankOneChartParameter e v (β v) ν) (t v)) *
              flatBorelFamily p φ ν (kpArchimedeanChartProduct D (fun v => B v)
                (fun v => kpRankOneChartCoordinate v (t v)) * (D.coverMap (D.restrictIn S b) * g)) := by
  let _ := D.adelicTopology
  choose β B hfin hsmooth hsupport hcompact hker using
    exists_placeChart D c hk hA hOpen hπ σ hσ U χ hχ η hη a ha
  refine ⟨β, B, hfin, hsmooth, hcompact, fun {φ} hφ hLaw ν t b g => ?_⟩
  let F (v : Places) := singletonArgument D hA (k := k) (k' := k') a t v
  let C (v : Places) := B v (kpRankOneChartCoordinate v (t v))
  have hc (i j : Places) (hij : i ≠ j) : Commute (C i) (F j) := by
    apply kpCommute_of_disjoint_projection D
    intro q
    by_cases hq : q = Sum.inr (kpInfinitePlaceOfIndex i)
    · right
      have hq' : q ∉ ({Sum.inr (kpInfinitePlaceOfIndex j)} : Set V) := fun h =>
        hij (kpInfinitePlaceOfIndex_injective (Sum.inr.inj (hq.symm.trans h)))
      unfold F singletonArgument
      rw [kpAdelicGLEval_projection_coverMap, RestrictedProductCocycleData.restrictIn_apply_of_notMem _ hq']
      rfl
    · exact Or.inl (hsupport i _ q hq)
  rw [kpArchimedeanIntertwiningArgument_simpleRoot_eq_list_prod D hA, mul_assoc]
  change flatBorelFamily p φ ν
    (((Finset.univ.toList : List Places).map F).prod * (D.coverMap (D.restrictIn S b) * g)) = _
  rw [flat_eval_list_prod (flatBorelFamily p φ ν) F C _ _ (Finset.nodup_toList _) hc
    (fun i => hker i hφ hLaw ν t), Finset.prod_map_toList]
  rfl

end Langlands.KazhdanPatterson
