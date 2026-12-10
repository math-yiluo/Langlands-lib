import Langlands.Covering.KazhdanPatterson.KPSimpleRootMajorant
import Langlands.Covering.KazhdanPatterson.KPIntertwiningPlaceSplit

/-! # The place arguments of an adelic simple-reflection kernel -/

noncomputable section

open Filter NumberField Set Matrix
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicGindikinKarpelevich (borelMatrixUpperUnipotent_entry)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

/-- Two lifts commute if at every place at least one of their projections is the identity. -/
theorem kpCommute_of_disjoint_projection (x y : E)
    (h : ∀ v : V, kpAdelicGLEval r v (p x) = 1 ∨ kpAdelicGLEval r v (p y) = 1) :
    Commute x y := by
  obtain ⟨a, rfl⟩ := D.coverMap_surjective x
  obtain ⟨b, rfl⟩ := D.coverMap_surjective y
  change D.coverMap a * D.coverMap b = D.coverMap b * D.coverMap a
  rw [← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro v
  change Commute (a v) (b v)
  have hcentral (z : (D.localCocycle v).Extension) (hz : z.right = 1) :
      z ∈ Subgroup.center (D.localCocycle v).Extension := by
    rw [show z = NormalizedTwoCocycle.Extension.inl (D.localCocycle v) z.left from
      NormalizedTwoCocycle.Extension.ext rfl hz]
    exact CentralTwoCocycle.inl_mem_center _ _
  rcases h v with hv | hv
  · rw [kpAdelicGLEval_projection_coverMap] at hv
    exact (Subgroup.mem_center_iff.mp (hcentral _ hv) (b v)).symm
  · rw [kpAdelicGLEval_projection_coverMap] at hv
    exact Subgroup.mem_center_iff.mp (hcentral _ hv) (a v)

/-- Restrict a representative of an adelic Weyl lift to a single infinite place. -/
def kpInfinitePlaceWeylLift (a : D.RestrictedLocalCovers) (v : NumberField.InfinitePlace K) : E :=
  D.coverMap (D.restrictIn ({Sum.inr v} : Set V) a)

variable {𝕜 : Type} [RCLike 𝕜] (P : ArchimedeanPlaceModel K 𝕜)

theorem kpAdelicGLEval_inclusion_of_ne (g : Langlands.GeneralLinear r 𝕜)
    (v : V) (hv : v ≠ Sum.inr P.place) :
    kpAdelicGLEval r v (P.inclusion r g) = 1 := by
  rcases v with v | v
  · apply Units.ext
    ext i j
    rw [← (kpAdelicGLEval r (Sum.inl v)).map_one, kpAdelicGLEval_apply_val,
      kpAdelicGLEval_apply_val]
    change (finitePlaceCompletionRingEquiv v).symm
      (AdelicGL.finite K r (P.inclusion r g) i j v) =
        (finitePlaceCompletionRingEquiv v).symm (AdelicGL.finite K r 1 i j v)
    rw [P.finite_inclusion, map_one]
  · exact P.completionComponent_inclusion_of_ne g (fun h => hv (congrArg Sum.inr h))

theorem kpAdelicGLEval_inclusion_self (g : Langlands.GeneralLinear r 𝕜) :
    kpAdelicGLEval r (Sum.inr P.place) (P.inclusion r g) =
      Matrix.GeneralLinearGroup.map P.ringEquiv.symm.toRingHom g := by
  apply Units.ext
  ext i j
  apply P.ringEquiv.injective
  change P.ringEquiv (kpAdelicGLEval r (Sum.inr P.place) (P.inclusion r g) i j) =
    P.ringEquiv (P.ringEquiv.symm (g i j))
  rw [RingEquiv.apply_symm_apply]
  exact congrArg (fun b : Langlands.GeneralLinear r 𝕜 => b i j) (P.component_inclusion g)

private theorem kpAdelicGLEval_permutation {R : Type*} [CommRing R] {S : Type*} [CommRing S]
    (f : R →+* S) (w : Equiv.Perm (Fin r)) :
    Matrix.GeneralLinearGroup.map f (permutation r R w) = permutation r S w := by
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, permutation_entry, permutation_entry]
  split_ifs <;> simp

/-- The place Weyl lift projects to the insertion of the unsigned inverse permutation
at that place. Its phase is inherited from the chosen representative. -/
theorem projection_kpInfinitePlaceWeylLift
    (a : D.RestrictedLocalCovers) (w : Equiv.Perm (Fin r))
    (ha : p (D.coverMap a) = permutation r (Adeles K) w⁻¹) :
    p (kpInfinitePlaceWeylLift D a P.place) = P.inclusion r (permutation r 𝕜 w⁻¹) := by
  apply kpAdelicGL_ext
  intro v
  rw [kpInfinitePlaceWeylLift, kpAdelicGLEval_projection_coverMap]
  by_cases hv : v = Sum.inr P.place
  · subst v
    rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ (mem_singleton _),
      ← kpAdelicGLEval_projection_coverMap, ha, kpAdelicGLEval_inclusion_self]
    change Matrix.GeneralLinearGroup.map (kpAdeleEval (Sum.inr P.place))
      (permutation r (Adeles K) w⁻¹) = _
    rw [kpAdelicGLEval_permutation, kpAdelicGLEval_permutation]
    rfl
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem a
        (show v ∉ ({Sum.inr P.place} : Set V) from hv),
      kpAdelicGLEval_inclusion_of_ne P _ v hv]
    rfl

variable {k k' : Fin r} (hk : k.val + 1 = k'.val)

local notation "s" => simpleReflection k k'
local notation "Roots" => permutationInversions r s⁻¹
local notation "root" => simpleReflectionInversionIndex hk

private theorem simpleRoot_lt (hk : k.val + 1 = k'.val) : k < k' := by
  change k.val < k'.val
  omega

private theorem borelMatrixUpperUnipotent_simpleRoot (Y : Roots → Adeles K) :
    (borelMatrixUpperUnipotent (weylInversionMatrix s Y)).val =
      transvectionUnit (simpleRoot_lt hk).ne (Y root) := by
  have hlt := simpleRoot_lt hk
  apply Units.ext
  ext i j
  rw [borelMatrixUpperUnipotent_entry, coe_transvectionUnit, Matrix.transvection,
    Matrix.add_apply, Matrix.one_apply]
  by_cases h : (i, j) = (k, k')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [ite_eq_left hlt, ite_eq_right hlt.ne, zero_add, Matrix.single_apply_same]
    have hm : (i, j) ∈ permutationInversions r (simpleReflection i j)⁻¹ :=
      (simpleReflectionInversionIndex hk).property
    rw [weylInversionMatrix, Matrix.of_apply, dite_eq_left hm]
    rfl
  · have hinv : (i, j) ∉ permutationInversions r s⁻¹ := by
      intro hi
      exact h (congrArg Subtype.val (eq_simpleReflectionInversionIndex hk ⟨_, hi⟩))
    have hs : ¬ (k = i ∧ k' = j) := fun h' => h (Prod.ext h'.1.symm h'.2.symm)
    rw [Matrix.single_apply_of_ne _ _ _ _ _ hs, add_zero]
    simp only [weylInversionMatrix, Matrix.of_apply, hinv, dite_false]
    by_cases hij : i < j <;> simp [hij, ne_of_lt]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension] (hA : ∀ a : A, a ^ n = 1)

include hA in
/-- The global additive lift of the simple inversion group is the canonical
power lift of its one transvection coordinate. -/
theorem borelSimpleRootLift_eq_kpAdelicTransvectionLift
    {σ : RationalGL K r →* E} (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (Y : Roots → Adeles K) :
    letI := D.adelicTopology
    borelSimpleRootLift U hk (Multiplicative.ofAdd Y) =
      kpAdelicTransvectionLift D (simpleRoot_lt hk).ne (Y root) := by
  let _ := D.adelicTopology
  let Z (i : Roots) := algebraMap K (Adeles K) ((n : K)⁻¹) * Y i
  have hZ : (Multiplicative.ofAdd Z) ^ n = Multiplicative.ofAdd Y := by
    change Multiplicative.ofAdd (n • Z) = Multiplicative.ofAdd Y
    congr 1
    funext i
    change n • (algebraMap K (Adeles K) ((n : K)⁻¹) * Y i) = Y i
    rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap K (Adeles K)), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), map_one, one_mul]
  have hproj : p (borelSimpleRootLift U hk (Multiplicative.ofAdd Z)) =
      transvectionUnit (simpleRoot_lt hk).ne (Z root) := by
    rw [borelSimpleRootLift_apply, map_borelUnipotentLift, borelMatrixUpperUnipotent_simpleRoot hk]
  rw [kpAdelicTransvectionLift, ← show p (borelSimpleRootLift U hk (Multiplicative.ofAdd Z)) =
    transvectionUnit (simpleRoot_lt hk).ne (algebraMap K (Adeles K) ((n : K)⁻¹) * Y root) from hproj,
    kpAdelicPowerOfLift_eq D hA, ← map_pow, hZ]

variable [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
/-- The product of canonical local lifts for the simple-root inversion family equals
the adelic canonical root lift. -/
theorem coverMap_kpIntertwiningUnipotentFamily_simpleRoot
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (Y : Roots → Adeles K) :
    D.coverMap (kpIntertwiningUnipotentFamily D hA s Y) =
      kpAdelicTransvectionLift D (simpleRoot_lt hk).ne (Y root) := by
  let _ := D.adelicTopology
  rw [kpIntertwiningUnipotentFamily, ← borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily
    D hA hOpen hπ σ hσ, ← borelSimpleRootLift_apply _ hk]
  exact borelSimpleRootLift_eq_kpAdelicTransvectionLift D hk hA _ Y

end Langlands.KazhdanPatterson
