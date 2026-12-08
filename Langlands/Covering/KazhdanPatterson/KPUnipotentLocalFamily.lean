import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalVectors

/-!
# The adelic unipotent lift as a family of local lifts

On the number field cover, the lift `borelUnipotentLift` of an adelic upper unitriangular matrix
`u` is the image under `D.coverMap` of the family of the canonical local lifts
`kpLocalUpperUnipotentLift` of the local matrices of `u`. Consequently the restriction of this
family to a set `S` of places is the family of the restriction of `u` along `1_S`, and, for a
finite set `S` of places such that every place outside `S` is tame, the lift lies in `G̃_𝔸(S)`
exactly when the entries of `u` are integral at the places outside `S`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Langlands.ClassFieldTheory.Local (discreteLocalValuation)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

section Local

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

variable {r : ℕ}

/-- An upper unitriangular matrix over a field lies in the integral subgroup of a subring exactly
when its entries above the diagonal lie in the subring. -/
theorem upperUnipotent_val_mem_integralSubgroup_iff {L : Type*} [Field L] (R : Subring L)
    (u : upperUnipotent r L) :
    u.val ∈ GeneralLinearGroup.integralSubgroup (Fin r) R ↔
      ∀ i j : Fin r, i < j → (u.val : Matrix (Fin r) (Fin r) L) i j ∈ R := by
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨fun h i j _ => h.1 i j, fun h => ?_⟩
  have hent (i j : Fin r) : (u.val : Matrix (Fin r) (Fin r) L) i j ∈ R := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h i j hij
    · rw [u.property.2 i]
      exact R.one_mem
    · rw [u.property.1 hji]
      exact R.zero_mem
  refine ⟨hent, fun i j => ?_⟩
  rw [Matrix.coe_units_inv]
  refine Langlands.Global.PrimitiveAdelicHeight.inv_mem_of_forall_mem R hent ?_ i j
  rw [Matrix.det_of_isUpperTriangular u.property.1, Finset.prod_eq_one fun i _ => u.property.2 i,
    inv_one]
  exact R.one_mem

/-- The local upper unitriangular matrix at a place of an adelic one. -/
def kpUpperUnipotentEval (v : V) : upperUnipotent r (Adeles K) →* upperUnipotent r (F v) :=
  ((kpAdelicGLEval r v).comp (upperUnipotent r (Adeles K)).subtype).codRestrict _ fun u => by
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, mem_upperUnipotent_iff]
    constructor
    · intro i j hji
      rw [kpAdelicGLEval_apply_val, u.property.1 hji, map_zero]
    · intro i
      rw [kpAdelicGLEval_apply_val, u.property.2 i, map_one]

theorem kpUpperUnipotentEval_val (v : V) (u : upperUnipotent r (Adeles K)) :
    (kpUpperUnipotentEval v u).val = kpAdelicGLEval r v u.val :=
  rfl

theorem kpUpperUnipotentEval_apply (v : V) (u : upperUnipotent r (Adeles K)) (i j : Fin r) :
    ((kpUpperUnipotentEval v u).val : Matrix (Fin r) (Fin r) (F v)) i j =
      kpAdeleEval v ((u.val : Matrix (Fin r) (Fin r) (Adeles K)) i j) :=
  rfl

theorem kpUpperUnipotentEval_borelMatrixUpperUnipotent_apply (v : V)
    (X : Matrix (Fin r) (Fin r) (Adeles K)) {i j : Fin r} (h : i < j) :
    ((kpUpperUnipotentEval v (borelMatrixUpperUnipotent X)).val : Matrix (Fin r) (Fin r) (F v))
      i j = kpAdeleEval v (X i j) := by
  rw [kpUpperUnipotentEval_apply, borelMatrixUpperUnipotent,
    unitriangularEntryEquiv_symm_apply_upper _ h]

/-- At a place where the idempotent `E` is `1`, multiplying the entries by `E` does not change the
local matrix. -/
theorem kpUpperUnipotentEval_borelMatrixUpperUnipotent_smul_of_eval_eq_one {E : Adeles K} {v : V}
    (hv : kpAdeleEval v E = 1) (X : Matrix (Fin r) (Fin r) (Adeles K)) :
    kpUpperUnipotentEval v (borelMatrixUpperUnipotent (E • X)) =
      kpUpperUnipotentEval v (borelMatrixUpperUnipotent X) := by
  apply unitriangularEntryEquiv.injective
  funext ij
  obtain ⟨⟨i, j⟩, h⟩ := ij
  change ((kpUpperUnipotentEval v (borelMatrixUpperUnipotent (E • X))).val :
      Matrix (Fin r) (Fin r) (F v)) i j =
    ((kpUpperUnipotentEval v (borelMatrixUpperUnipotent X)).val : Matrix (Fin r) (Fin r) (F v)) i j
  rw [kpUpperUnipotentEval_borelMatrixUpperUnipotent_apply _ _ h,
    kpUpperUnipotentEval_borelMatrixUpperUnipotent_apply _ _ h, Matrix.smul_apply, smul_eq_mul,
    map_mul, hv, one_mul]

/-- At a place where the idempotent `E` is `0`, multiplying the entries by `E` gives the local
matrix `1`. -/
theorem kpUpperUnipotentEval_borelMatrixUpperUnipotent_smul_of_eval_eq_zero {E : Adeles K}
    {v : V} (hv : kpAdeleEval v E = 0) (X : Matrix (Fin r) (Fin r) (Adeles K)) :
    kpUpperUnipotentEval v (borelMatrixUpperUnipotent (E • X)) = 1 := by
  apply unitriangularEntryEquiv.injective
  funext ij
  obtain ⟨⟨i, j⟩, h⟩ := ij
  change ((kpUpperUnipotentEval v (borelMatrixUpperUnipotent (E • X))).val :
      Matrix (Fin r) (Fin r) (F v)) i j = (1 : Matrix (Fin r) (Fin r) (F v)) i j
  rw [kpUpperUnipotentEval_borelMatrixUpperUnipotent_apply _ _ h, Matrix.smul_apply, smul_eq_mul,
    map_mul, hv, zero_mul, Matrix.one_apply_ne (ne_of_lt h)]

/-- Multiplying the coordinates by a scalar multiplies the Weyl inversion matrix by it. -/
theorem weylInversionMatrix_smul {R : Type*} [Semiring R] (w : Equiv.Perm (Fin r)) (E : R)
    (Y : permutationInversions r w⁻¹ → R) :
    weylInversionMatrix w (E • Y) = E • weylInversionMatrix w Y := by
  ext i j
  simp only [weylInversionMatrix, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

end Local

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The family of the canonical local lifts `kpLocalUpperUnipotentLift` of the local matrices of
an adelic upper unitriangular matrix. At almost every place the place is tame and the local matrix
is integral, so the local lift lies in the lifted level. -/
def kpUnipotentLocalFamily (u : upperUnipotent r (Adeles K)) : D.RestrictedLocalCovers :=
  ⟨fun v => kpLocalUpperUnipotentLift D hA v (kpUpperUnipotentEval v u), by
    filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n,
      ((kpNumberFieldAdelicLinearHomeomorph (K := K) n r).symm u.val).eventually] with v hv hu
    rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply] at hu
    exact kpLocalUpperUnipotentLift_mem_liftedLevel D hA v hv _ hu⟩

theorem kpUnipotentLocalFamily_apply (u : upperUnipotent r (Adeles K)) (v : V) :
    kpUnipotentLocalFamily D hA u v = kpLocalUpperUnipotentLift D hA v (kpUpperUnipotentEval v u) :=
  rfl

/-- `kpUnipotentLocalFamily` as a homomorphism. -/
def kpUnipotentLocalFamilyHom : upperUnipotent r (Adeles K) →* D.RestrictedLocalCovers where
  toFun := kpUnipotentLocalFamily D hA
  map_one' := by
    apply RestrictedProduct.ext
    intro v
    rw [kpUnipotentLocalFamily_apply, map_one, map_one]
    rfl
  map_mul' a b := by
    apply RestrictedProduct.ext
    intro v
    rw [kpUnipotentLocalFamily_apply, map_mul, map_mul]
    rfl

/-- The image of the family of local lifts projects to the given matrix. -/
theorem projection_coverMap_kpUnipotentLocalFamily (u : upperUnipotent r (Adeles K)) :
    kpNumberFieldAdelicProjection D (D.coverMap (kpUnipotentLocalFamily D hA u)) = u.val := by
  apply kpAdelicGL_ext
  intro v
  rw [kpAdelicGLEval_projection_coverMap]
  exact projection_kpLocalUpperUnipotentLift D hA v (kpUpperUnipotentEval v u)

/-- **The adelic unipotent lift is the product of the local lifts.** For the unipotent lift family
of the number field cover, the lift `borelUnipotentLift` of the upper unitriangular matrix with
entries `X i j` (`i < j`) is the image of the family of the canonical local lifts of its local
matrices. Both sides are homomorphic splittings of the adelic upper unitriangular group, which is
uniquely `n`-divisible. -/
theorem borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in Filter.cofinite,
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (X : Matrix (Fin r) (Fin r) (Adeles K)) :
    letI := D.adelicTopology
    borelUnipotentLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) X =
      D.coverMap (kpUnipotentLocalFamily D hA (borelMatrixUpperUnipotent X)) := by
  letI := D.adelicTopology
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : (kpNumberFieldAdelicProjection D).ker ≤ Subgroup.center D.cocycle.Extension :=
    fun z hz => Subgroup.mem_center_iff.mpr fun y =>
      (kpNumberFieldAdelicProjection_ker_commute D z hz y).symm
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  set U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  set L := borelUnipotentSplitting hcent hpow hn hsurj
  rw [borelUnipotentLift_eq_compatible U L.val (isCompatibleBorelLift_splitting U hn hcent hpow hsurj)]
  have hunit : IsUnit (n : Adeles K) := by
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hnK).map (algebraMap K (Adeles K))
  have heq := hom_eq_of_pow_surjective hcent hpow
    (upperUnipotentUnitPowerHomeomorph (n := r) n hunit).surjective L.val
    (D.coverMap.comp (kpUnipotentLocalFamilyHom D hA)) fun a => by
      rw [L.property, MonoidHom.comp_apply]
      exact (projection_coverMap_kpUnipotentLocalFamily D hA a).symm
  exact DFunLike.congr_fun heq _

/-- The restriction to `S` of the family of local lifts is the family of the matrix with entries
multiplied by `1_S`. -/
theorem restrictIn_kpUnipotentLocalFamily (S : Set V) (X : Matrix (Fin r) (Fin r) (Adeles K)) :
    D.restrictIn S (kpUnipotentLocalFamily D hA (borelMatrixUpperUnipotent X)) =
      kpUnipotentLocalFamily D hA (borelMatrixUpperUnipotent (kpPlaceSetIdempotent S • X)) := by
  apply RestrictedProduct.ext
  intro v
  by_cases hv : v ∈ S
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ hv, kpUnipotentLocalFamily_apply,
      kpUnipotentLocalFamily_apply,
      kpUpperUnipotentEval_borelMatrixUpperUnipotent_smul_of_eval_eq_one
        (kpAdeleEval_kpPlaceSetIdempotent_of_mem hv)]
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _ hv, kpUnipotentLocalFamily_apply,
      kpUpperUnipotentEval_borelMatrixUpperUnipotent_smul_of_eval_eq_zero
        (kpAdeleEval_kpPlaceSetIdempotent_of_notMem hv), map_one]

/-- The restriction to the complement of `S` of the family of local lifts is the family of the
matrix with entries multiplied by `1 - 1_S`. -/
theorem restrictIn_compl_kpUnipotentLocalFamily (S : Set V)
    (X : Matrix (Fin r) (Fin r) (Adeles K)) :
    D.restrictIn Sᶜ (kpUnipotentLocalFamily D hA (borelMatrixUpperUnipotent X)) =
      kpUnipotentLocalFamily D hA
        (borelMatrixUpperUnipotent ((1 - kpPlaceSetIdempotent S) • X)) := by
  apply RestrictedProduct.ext
  intro v
  by_cases hv : v ∈ S
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _ (Set.notMem_compl_iff.mpr hv),
      kpUnipotentLocalFamily_apply,
      kpUpperUnipotentEval_borelMatrixUpperUnipotent_smul_of_eval_eq_zero
        (kpAdeleEval_one_sub_kpPlaceSetIdempotent_of_mem hv), map_one]
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ (Set.mem_compl hv),
      kpUnipotentLocalFamily_apply, kpUnipotentLocalFamily_apply,
      kpUpperUnipotentEval_borelMatrixUpperUnipotent_smul_of_eval_eq_one
        (kpAdeleEval_one_sub_kpPlaceSetIdempotent_of_notMem hv)]

/-- At a tame place where the local matrix is integral, the local lift lies in the lifted level. -/
theorem kpUnipotentLocalFamily_mem_liftedLevel {v : V} (hv : v ∈ kpNumberFieldTamePlaces n)
    (u : upperUnipotent r (Adeles K))
    (hu : ∀ i j : Fin r, i < j → kpAdeleEval v ((u.val : Matrix (Fin r) (Fin r) (Adeles K)) i j) ∈ O v) :
    kpUnipotentLocalFamily D hA u v ∈ D.liftedLevel v := by
  refine kpLocalUpperUnipotentLift_mem_liftedLevel D hA v hv _ ?_
  rw [adelicTameLinearLevel, ite_eq_left hv,
    upperUnipotent_val_mem_integralSubgroup_iff (O v) (kpUpperUnipotentEval v u)]
  exact hu

/-- Outside `S`, the local matrices of the projection of an element of `G̃_𝔸(S)` lie in the
tame level. -/
theorem kpAdelicGLEval_projection_mem_of_mem_kpPlaceSetCover {S : Finset V}
    {g : D.cocycle.Extension} (hg : g ∈ kpPlaceSetCover D S) {v : V} (hv : v ∉ S) :
    kpAdelicGLEval r v (kpNumberFieldAdelicProjection D g) ∈
      adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v := by
  classical
  obtain ⟨x, hx, rfl⟩ := hg
  have hxv := hx v
  simp only [hv, ↓reduceIte] at hxv
  rw [kpAdelicGLEval_projection_coverMap]
  exact ((D.mem_liftedLevel_iff v _).mp hxv).2

/-- **Membership of the unipotent lift in `G̃_𝔸(S)`.** If every place outside `S` is tame, the
image of the family of local lifts of `u` lies in `G̃_𝔸(S)` exactly when the entries of `u` above
the diagonal are integral at every place outside `S`. -/
theorem coverMap_kpUnipotentLocalFamily_mem_kpPlaceSetCover_iff {S : Finset V}
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n) (u : upperUnipotent r (Adeles K)) :
    D.coverMap (kpUnipotentLocalFamily D hA u) ∈ kpPlaceSetCover D S ↔
      ∀ v ∉ S, ∀ i j : Fin r, i < j →
        kpAdeleEval v ((u.val : Matrix (Fin r) (Fin r) (Adeles K)) i j) ∈ O v := by
  classical
  constructor
  · intro h v hv
    have hm := kpAdelicGLEval_projection_mem_of_mem_kpPlaceSetCover D h hv
    rw [projection_coverMap_kpUnipotentLocalFamily, ← kpUpperUnipotentEval_val, adelicTameLinearLevel,
      ite_eq_left (hS v hv), upperUnipotent_val_mem_integralSubgroup_iff] at hm
    exact hm
  · intro h
    refine ⟨kpUnipotentLocalFamily D hA u, fun v => ?_, rfl⟩
    change kpUnipotentLocalFamily D hA u v ∈ (if v ∈ S then ⊤ else D.liftedLevel v)
    split_ifs with hv
    · exact Subgroup.mem_top _
    · exact kpUnipotentLocalFamily_mem_liftedLevel D hA (hS v hv) u (h v hv)

end Cover

end Langlands.KazhdanPatterson
