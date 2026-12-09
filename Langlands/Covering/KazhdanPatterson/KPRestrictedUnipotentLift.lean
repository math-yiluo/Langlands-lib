import Langlands.Covering.KazhdanPatterson.KPUnipotentLocalFamily
import Langlands.Covering.GenuineBorelColumnLift

/-!
# The lifted adelic upper unitriangular group as a restricted product of local lifts

On the adelic cover of `GL_r(𝔸_K)` given by restricted product cocycle data `D` with the tame
levels, the canonical local lifts `kpLocalUpperUnipotentLift` of the upper unitriangular groups
`N(K_v)` assemble into a homomorphic lift of `N(𝔸_K)`: the image under `D.coverMap` of the family
of the local lifts of the components. At almost every place the component is integral, and its
local lift lies in the lifted level. This lift agrees with every block lift of a unipotent lift
family, because homomorphic lifts of the `n`-divisible groups of block matrices through a
projection with central kernel killed by `n` are unique.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- At almost every place the component of an adelic upper unitriangular matrix lies in the tame
level. -/
theorem eventually_kpUpperUnipotentEval_mem (u : upperUnipotent r (Adeles K)) :
    ∀ᶠ v in Filter.cofinite, (kpUpperUnipotentEval v u).val ∈
      adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v := by
  filter_upwards [((kpNumberFieldAdelicLinearHomeomorph (K := K) n r).symm u.val).eventually]
    with v hv
  rwa [kpNumberFieldAdelicLinearHomeomorph_symm_apply] at hv

/-- The canonical local lift of a unipotent matrix in the tame level lies in the lifted level:
at a tame place by `kpLocalUpperUnipotentLift_mem_liftedLevel`, and at the other places because
the level is trivial there. -/
theorem kpLocalUpperUnipotentLift_mem_liftedLevel_of_mem (v : V) (u : upperUnipotent r (F v))
    (hu : u.val ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v) :
    kpLocalUpperUnipotentLift D hA v u ∈ D.liftedLevel v := by
  by_cases hv : v ∈ kpNumberFieldTamePlaces n
  · exact kpLocalUpperUnipotentLift_mem_liftedLevel D hA v hv u hu
  · have hu1 : u = 1 := by
      rw [adelicTameLinearLevel, ite_eq_right hv] at hu
      exact Subtype.ext (Subgroup.mem_bot.mp hu)
    rw [hu1, map_one]
    exact (D.liftedLevel v).one_mem

/-- The family of the canonical local lifts of the components of an adelic upper unitriangular
matrix, as an element of the restricted product of the local covers. -/
def kpRestrictedUpperUnipotentFamily : upperUnipotent r (Adeles K) →* D.RestrictedLocalCovers :=
  kpUnipotentLocalFamilyHom D hA

@[simp]
theorem kpRestrictedUpperUnipotentFamily_apply (u : upperUnipotent r (Adeles K)) (v : V) :
    kpRestrictedUpperUnipotentFamily D hA u v =
      kpLocalUpperUnipotentLift D hA v (kpUpperUnipotentEval v u) :=
  rfl

/-- The homomorphic lift of `N(𝔸_K)` to the adelic cover given by the canonical local lifts. -/
def kpRestrictedUpperUnipotentLift : upperUnipotent r (Adeles K) →* D.cocycle.Extension :=
  D.coverMap.comp (kpRestrictedUpperUnipotentFamily D hA)

theorem kpRestrictedUpperUnipotentLift_apply (u : upperUnipotent r (Adeles K)) :
    kpRestrictedUpperUnipotentLift D hA u = D.coverMap (kpRestrictedUpperUnipotentFamily D hA u) :=
  rfl

/-- The adelic projection of the canonical lift of `u` is the embedded unipotent matrix
`u.val`. -/
theorem kpNumberFieldAdelicProjection_kpRestrictedUpperUnipotentLift
    (u : upperUnipotent r (Adeles K)) :
    kpNumberFieldAdelicProjection D (kpRestrictedUpperUnipotentLift D hA u) = u.val := by
  apply kpAdelicGL_ext
  intro v
  rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  change projection (D.localCocycle v)
      (kpLocalUpperUnipotentLift D hA v (kpUpperUnipotentEval v u)) = kpAdelicGLEval r v u.val
  exact projection_kpLocalUpperUnipotentLift D hA v _

/-- The lift of `N(𝔸_K)` by the canonical local lifts agrees with every block lift of a
unipotent lift family: both are homomorphic lifts of the `n`-divisible group of block matrices. -/
theorem isCompatibleBorelLift_kpRestrictedUpperUnipotentLift
    [TopologicalSpace D.cocycle.Extension] {σ : RationalGL K r →* D.cocycle.Extension}
    (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ) :
    IsCompatibleBorelLift U (kpRestrictedUpperUnipotentLift D hA) := by
  intro a b h X
  let j := (adelicBlockUnipotentHom K r h).codRestrict (upperUnipotent r (Adeles K))
    fun Y => blockUnipotent_mem_upperUnipotent h (Multiplicative.toAdd Y)
  have heq : (kpRestrictedUpperUnipotentLift D hA).comp j = U.lift h :=
    hom_eq_of_pow_surjective (kpNumberFieldAdelicProjection_ker_le_center D)
      (fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z (MonoidHom.mem_ker.mp hz))
      (adelicBlockUnipotentPowerHomeomorph K a b (Nat.pos_of_neZero n)).surjective _ _
      fun Y => by
        change kpNumberFieldAdelicProjection D (kpRestrictedUpperUnipotentLift D hA (j Y)) =
          kpNumberFieldAdelicProjection D (U.lift h Y)
        rw [kpNumberFieldAdelicProjection_kpRestrictedUpperUnipotentLift]
        exact (U.isUnipotentLift h Y).symm
  exact DFunLike.congr_fun heq X

/-- Every block lift of a unipotent lift family is the image under `D.coverMap` of the family of
the canonical local lifts of the components. -/
theorem UnipotentLiftFamily.lift_eq_coverMap_kpRestrictedUpperUnipotentFamily
    [TopologicalSpace D.cocycle.Extension] {σ : RationalGL K r →* D.cocycle.Extension}
    (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ) {a b : ℕ} (h : a + b = r)
    (X : AdelicBlockUnipotent K a b) :
    U.lift h X = D.coverMap (kpRestrictedUpperUnipotentFamily D hA
      ⟨blockUnipotent h (Multiplicative.toAdd X), blockUnipotent_mem_upperUnipotent h _⟩) :=
  (isCompatibleBorelLift_kpRestrictedUpperUnipotentLift D hA U h X).symm

/-- The column section `ñ(X)` of `N(𝔸_K)` along a unipotent lift family is the image under
`D.coverMap` of the family of the canonical local lifts of the components of `1 + X⁺`. -/
theorem borelUnipotentLift_eq_coverMap_kpRestrictedUpperUnipotentFamily
    [TopologicalSpace D.cocycle.Extension] {σ : RationalGL K r →* D.cocycle.Extension}
    (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
    (X : Matrix (Fin r) (Fin r) (Adeles K)) :
    borelUnipotentLift U X =
      D.coverMap (kpRestrictedUpperUnipotentFamily D hA (borelMatrixUpperUnipotent X)) :=
  borelUnipotentLift_eq_compatible U _ (isCompatibleBorelLift_kpRestrictedUpperUnipotentLift D hA U) X

end Langlands.KazhdanPatterson
