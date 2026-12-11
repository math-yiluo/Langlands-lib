import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerGaussExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalCover
import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianProof
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts

/-! # The local weights `(ω_* μ)_v` of the rank-two Whittaker calculation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open Langlands.ClassFieldTheory.Global (exponentMod localPowers)
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  (S : Finset (FinitePlace K))
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)

local notation "ν" => kpRankTwoWhittakerLocalWeight D S hB ωStar
local notation "T" => kpRankTwoWhittakerLocalTorus D S

section Torus

omit [NeZero n] in
theorem mem_localTorus_iff (v : NumberFieldPlace K) (x : (D.localCocycle v).Extension) :
    x ∈ T v ↔ ∃ t ∈ kpRankTwoWhittakerTorusCoordinates n S v,
      projection (D.localCocycle v) x = diagonalMatrixUnits (placeCompletion K v) t := by
  constructor
  · rintro ⟨t, ht, hx⟩
    exact ⟨t, ht, hx.symm⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨t, ht, hx.symm⟩

omit [NeZero n] in
theorem mem_coordinates_inr (w : InfinitePlace K) (t : Fin 2 → (placeCompletion K (.inr w))ˣ) :
    t ∈ kpRankTwoWhittakerTorusCoordinates n S (.inr w) :=
  Subgroup.mem_top t

omit [NeZero n] in
theorem mem_coordinates_inl_of_not_mem {v : FinitePlace K} (hv : v ∉ S)
    (t : Fin 2 → (placeCompletion K (.inl v))ˣ) :
    t ∈ kpRankTwoWhittakerTorusCoordinates n S (.inl v) ↔
      ∀ i, Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (t i) ∈
        (exponentMod v n).ker := by
  classical
  simp only [kpRankTwoWhittakerTorusCoordinates, hv, ite_false]
  rw [Subgroup.mem_pi]
  exact ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

omit [NeZero n] in
theorem mem_coordinates_inl_of_mem {v : FinitePlace K} (hv : v ∈ S)
    (t : Fin 2 → (placeCompletion K (.inl v))ˣ) :
    t ∈ kpRankTwoWhittakerTorusCoordinates n S (.inl v) ↔
      Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (t 0) ∈ localPowers v n := by
  classical
  simp only [kpRankTwoWhittakerTorusCoordinates, hv, ite_true]
  rfl

omit [NeZero n] in
theorem inl_mem_localTorus (v : NumberFieldPlace K) (a : rootsOfUnity n K) :
    inl (D.localCocycle v) a ∈ T v :=
  ⟨1, Subgroup.one_mem _, by rw [map_one]; rfl⟩

end Torus

section Weight

theorem weight_of_mem {v : NumberFieldPlace K} {x : (D.localCocycle v).Extension} (hx : x ∈ T v) :
    ν v x = (kpLocalSphericalCharacter D T hB ωStar v ⟨x, hx⟩ : ℂ) := by
  unfold kpRankTwoWhittakerLocalWeight
  rw [dite_eq_left hx]

theorem weight_of_not_mem {v : NumberFieldPlace K} {x : (D.localCocycle v).Extension}
    (hx : x ∉ T v) : ν v x = 0 := by
  unfold kpRankTwoWhittakerLocalWeight
  rw [dite_eq_right hx]

theorem weight_of_mem' {v : NumberFieldPlace K} {x : (D.localCocycle v).Extension}
    (hx : x ∈ T v) :
    ν v x = (ωStar (kpLocalSubgroupEmbedding D T v ⟨x, hx⟩) : ℂ) *
      (borelHalfModulus (kpNumberFieldAdelicProjection D)
        ⟨(kpLocalSubgroupEmbedding D T v ⟨x, hx⟩ : D.cocycle.Extension),
          hB (kpLocalSubgroupEmbedding D T v ⟨x, hx⟩).property⟩ : ℂ) := by
  rw [weight_of_mem D S hB ωStar hx]
  rfl

theorem weight_mul_of_mem_left {v : NumberFieldPlace K} {x : (D.localCocycle v).Extension}
    (hx : x ∈ T v) (y : (D.localCocycle v).Extension) : ν v (x * y) = ν v x * ν v y := by
  by_cases hy : y ∈ T v
  · rw [weight_of_mem D S hB ωStar (mul_mem hx hy), weight_of_mem D S hB ωStar hx,
      weight_of_mem D S hB ωStar hy, ← Units.val_mul, ← map_mul]
    rfl
  · have hxy : x * y ∉ T v := fun h => hy (by simpa using mul_mem (inv_mem hx) h)
    rw [weight_of_not_mem D S hB ωStar hxy, weight_of_not_mem D S hB ωStar hy, mul_zero]

theorem weight_mul_of_mem_right {v : NumberFieldPlace K} (x : (D.localCocycle v).Extension)
    {y : (D.localCocycle v).Extension} (hy : y ∈ T v) : ν v (x * y) = ν v x * ν v y := by
  by_cases hx : x ∈ T v
  · exact weight_mul_of_mem_left D S hB ωStar hx y
  · have hxy : x * y ∉ T v := fun h => hx (by simpa using mul_mem h (inv_mem hy))
    rw [weight_of_not_mem D S hB ωStar hxy, weight_of_not_mem D S hB ωStar hx, zero_mul]

theorem weight_ne_zero_iff {v : NumberFieldPlace K} {x : (D.localCocycle v).Extension} :
    ν v x ≠ 0 ↔ x ∈ T v := by
  constructor
  · intro h
    by_contra hx
    exact h (weight_of_not_mem D S hB ωStar hx)
  · intro hx
    rw [weight_of_mem D S hB ωStar hx]
    exact Units.ne_zero _

theorem borelHalfModulus_eq_one_of_projection {e : D.cocycle.Extension}
    (he : e ∈ borelPreimage (kpNumberFieldAdelicProjection D))
    (hp : kpNumberFieldAdelicProjection D e = 1) :
    borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨e, he⟩ = 1 := by
  change (parabolicHalfCharacter K _).toMonoidHom
    ((kpNumberFieldAdelicProjection D).subgroupComap _ ⟨e, he⟩) = 1
  have h : (kpNumberFieldAdelicProjection D).subgroupComap _ ⟨e, he⟩ = 1 := Subtype.ext hp
  rw [h, map_one]

variable (ε : rootsOfUnity n K →* ℂˣ)

/-- On the central coefficients the local weight is the genuine character. -/
theorem weight_inl (hε : ∀ (a : rootsOfUnity n K)
      (h : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S), ωStar ⟨_, h⟩ = ε a)
    (v : NumberFieldPlace K) (a : rootsOfUnity n K) :
    ν v (inl (D.localCocycle v) a) = ε a := by
  classical
  rw [weight_of_mem' D S hB ωStar (inl_mem_localTorus D S v a)]
  have he : (kpLocalSubgroupEmbedding D T v ⟨inl (D.localCocycle v) a,
      inl_mem_localTorus D S v a⟩ : D.cocycle.Extension) = inl D.cocycle a :=
    RestrictedProductCocycleData.localEmbedding_inl D v a
  have h1 : ωStar (kpLocalSubgroupEmbedding D T v ⟨inl (D.localCocycle v) a,
      inl_mem_localTorus D S v a⟩) = ε a := by
    rw [← hε a (he ▸ (kpLocalSubgroupEmbedding D T v _).property)]
    exact congrArg ωStar (Subtype.ext he)
  have h2 : borelHalfModulus (kpNumberFieldAdelicProjection D)
      ⟨kpLocalSubgroupEmbedding D T v ⟨inl (D.localCocycle v) a, inl_mem_localTorus D S v a⟩,
        hB (kpLocalSubgroupEmbedding D T v _).property⟩ = 1 := by
    apply borelHalfModulus_eq_one_of_projection
    rw [he]
    exact (kpNumberFieldAdelicProjection_eq_one_iff D _).mpr (by simp)
  rw [h1, h2, Units.val_one, mul_one]

theorem weight_inl_mul (hε : ∀ (a : rootsOfUnity n K)
      (h : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S), ωStar ⟨_, h⟩ = ε a)
    (v : NumberFieldPlace K) (a : rootsOfUnity n K) (x : (D.localCocycle v).Extension) :
    ν v (inl (D.localCocycle v) a * x) = ε a * ν v x := by
  rw [weight_mul_of_mem_left D S hB ωStar (inl_mem_localTorus D S v a),
    weight_inl D S hB ωStar ε hε]

omit [NeZero n] in
/-- The local embedding does not depend on the decidable equality used to build it. -/
theorem localEmbedding_decEq (i₁ i₂ : DecidableEq (NumberFieldPlace K)) (v : NumberFieldPlace K)
    (x : (D.localCocycle v).Extension) :
    @RestrictedProductCocycleData.localEmbedding _ _ _ _ _ _ D i₁ v x =
      @RestrictedProductCocycleData.localEmbedding _ _ _ _ _ _ D i₂ v x := by
  rw [Subsingleton.elim i₁ i₂]

omit [NeZero n] in
theorem localTorus_le_preimage (v : NumberFieldPlace K) : T v ≤ kpLocalTorusPreimage D v :=
  fun y hy => by
    obtain ⟨t, -, ht⟩ := (mem_localTorus_iff D S v y).mp hy
    exact ⟨t, ht.symm⟩

/-- At a finite place outside `S` the weight is one on the lifted level. -/
theorem weight_eq_one_of_mem_liftedLevel (L : KPRankTwoWhittakerLevels D S)
    (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar) {v : FinitePlace K} (hv : v ∉ S)
    {x : (D.localCocycle (.inl v)).Extension} (hxL : x ∈ D.liftedLevel (.inl v))
    (hxT : x ∈ T (.inl v)) : ν (.inl v) x = 1 := by
  classical
  rw [weight_of_mem D S hB ωStar hxT, kpLocalSphericalCharacter_eq_one D T hB ωStar
    (kpAdelicLocalProduct_le_kpAdelicTorusPreimage D T (localTorus_le_preimage D S))
    (.inl v) (L.tameAway v hv) ?_ ⟨x, hxT⟩ hxL, Units.val_one]
  intro m hm h hh
  have hlev : m ∈ KPRankTwoWhittakerLevels.localLevel D L v := by
    unfold KPRankTwoWhittakerLevels.localLevel
    rw [dite_eq_right hv]
    exact hm.1
  have hmem : (letI := Classical.decEq (NumberFieldPlace K); D.localEmbedding (.inl v) m) ∈
      kpRankTwoWhittakerAdelicTorus D S := by
    have hp := h.property
    rw [hh, localEmbedding_decEq D _ (Classical.decEq _)] at hp
    exact hp
  rw [← hL v ⟨m, hlev⟩ hmem]
  congr 1
  exact Subtype.ext (hh.trans (localEmbedding_decEq D _ _ _ _))

end Weight

section Unipotent

omit [NeZero n] in
theorem blockUnipotent_one_one {R : Type*} [CommRing R] (X : Matrix (Fin 1) (Fin 1) R) :
    GeneralLinear.blockUnipotent (show 1 + 1 = 2 from rfl) X =
      Langlands.Geometry.Building.GeneralLinearParahoric.transvectionUnit fin2_zero_ne_one
        (X 0 0) := by
  apply Units.ext
  rw [Langlands.Geometry.Building.GeneralLinearParahoric.coe_transvectionUnit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinear.blockUnipotent_val, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transvection] <;> rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {σ : RationalGL K 2 →* D.cocycle.Extension}
  (U : letI := D.adelicTopology
    UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)

/-- Elements of the lifted local unipotent subgroup lie over upper unipotent matrices. -/
theorem projection_of_mem_localUnipotent {v : NumberFieldPlace K}
    {x : (D.localCocycle v).Extension} (hx : x ∈ kpRankTwoWhittakerLocalUnipotent D U v) :
    projection (D.localCocycle v) x =
      Langlands.Geometry.Building.GeneralLinearParahoric.transvectionUnit fin2_zero_ne_one
        ((projection (D.localCocycle v) x : Matrix (Fin 2) (Fin 2) (placeCompletion K v)) 0 1) := by
  classical
  let _ := D.adelicTopology
  obtain ⟨Y, hY⟩ := hx
  have h1 := (U.isUnipotentLift (show 1 + 1 = 2 from rfl)) (Multiplicative.toAdd Y)
  rw [ofAdd_toAdd] at h1
  have hloc : x.right = kpAdelicGLEval 2 v (GeneralLinear.blockUnipotent (show 1 + 1 = 2 from rfl)
      (Multiplicative.toAdd Y)) := by
    rw [← h1, hY, localEmbedding_decEq D _ inferInstance,
      kpAdelicGLEval_projection_localEmbedding_self]
  have hmap : kpAdelicGLEval 2 v (GeneralLinear.blockUnipotent (show 1 + 1 = 2 from rfl)
      (Multiplicative.toAdd Y)) = GeneralLinear.blockUnipotent (show 1 + 1 = 2 from rfl)
        ((Multiplicative.toAdd Y).map (kpAdeleEval v)) :=
    GeneralLinear.map_blockUnipotent _ _ _
  have hx : x.right = Langlands.Geometry.Building.GeneralLinearParahoric.transvectionUnit
      fin2_zero_ne_one (((Multiplicative.toAdd Y).map (kpAdeleEval v)) 0 0) := by
    rw [hloc, hmap, blockUnipotent_one_one]
  change x.right = Langlands.Geometry.Building.GeneralLinearParahoric.transvectionUnit
    fin2_zero_ne_one ((x.right : Matrix (Fin 2) (Fin 2) (placeCompletion K v)) 0 1)
  rw [hx, coe_upper]
  simp

end Unipotent

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
