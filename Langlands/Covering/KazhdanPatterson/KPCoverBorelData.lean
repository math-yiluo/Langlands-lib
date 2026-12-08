import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.Covering.GenuineBorelUnipotentSplitting
import Langlands.Global.AdelicBlockEisensteinRoots
import Langlands.Global.AdelicIwasawaIntegrationProof
import Langlands.Group.GL.SingletonBlocks
import Langlands.Group.GL.UpperBruhatCells

/-!
# Borel data of the Kazhdan–Patterson cover

The standard Borel subgroup of the group scheme `GL_r` is the block parabolic of the block shape
`(1, …, 1)`. This module records the facts about it that the covering statements of
`Langlands.Covering.CentralCoverEisensteinStatements` ask for, for the adelic cover of
Kazhdan–Patterson:

* the adelic points of its unipotent radical are the upper unitriangular adelic matrices
  (`kpBorelUnipotentMatrices`);
* the canonical homomorphic lift of the upper unitriangular adelic group to the cover
  (`Langlands.Covering.GenuineAutomorphic.borelUnipotentSplitting`) gives a lift
  `kpBorelUnipotentLift` of the adelic unipotent radical, which is a unipotent lift in the sense
  of `Langlands.Covering.CentralCover.IsUnipotentLift` (Mœglin–Waldspurger I.1.3 (3));
* the archimedean standard compact subgroup of the linear group is the preimage of the
  adelic standard maximal compact subgroup under the inclusion of archimedean points
  (`kpArchimedeanCompact_eq_comap_ofInfinite`).
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Topology
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Global.AdelicGroupPoints
open Langlands.Covering.CentralCover (IsUnipotentLift)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear (BlockShape upperUnipotent)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

section Borel

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

local notation "𝕜" => CommRingCat.of K
local notation "wt" => blockShapeWeight (BlockShape.singletons r)
local notation "GLG" => groupScheme (Fin r) 𝕜
local notation "Uni" => blockUnipotentScheme (Fin r) 𝕜 wt
local notation "pB" => blockParabolicHom (Fin r) 𝕜 wt
local notation "uB" => blockUnipotentHom (Fin r) 𝕜 wt
local notation "iUB" =>
  AdelicBlockEisensteinGeometry.blockUnipotentInclusion K (BlockShape.singletons r)

/-- A point of the adelic unipotent radical of the Borel subgroup is an upper unitriangular
adelic matrix. -/
theorem adelicEquiv_mem_upperUnipotent (x : AdelicGroupPoints K GLG)
    (hx : x ∈ parabolicUnipotentImage K pB iUB) :
    GeneralLinearGroupPoints.adelicEquiv K r x ∈ upperUnipotent r (Adeles K) := by
  obtain ⟨v, rfl⟩ := hx
  have hcomp : iUB ≫ pB = uB :=
    AdelicBlockEisensteinGeometry.blockUnipotentInclusion_comp K (BlockShape.singletons r)
  let w := AdelicBlockEisensteinGeometry.blockUnipotentPointsEquiv K (BlockShape.singletons r)
    (CommAlgCat.of K (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)) v
  have hw : GeneralLinearGroupPoints.adelicEquiv K r ((map K Uni GLG (iUB ≫ pB)).toMonoidHom v) =
      w.val := by
    rw [hcomp]
    rfl
  rw [hw, ← BlockShape.singletons_unipotentSubgroup]
  exact w.property

/-- The adelic points of the unipotent radical of the Borel subgroup, as upper unitriangular
adelic matrices. -/
def kpBorelUnipotentMatrices :
    parabolicUnipotentImage K pB iUB →* upperUnipotent r (Adeles K) :=
  ((GeneralLinearGroupPoints.adelicEquiv K r).toMonoidHom.comp
      (parabolicUnipotentImage K pB iUB).subtype).codRestrict _
    (fun x => adelicEquiv_mem_upperUnipotent K r x.val x.property)

@[simp]
theorem kpBorelUnipotentMatrices_val (x : parabolicUnipotentImage K pB iUB) :
    (kpBorelUnipotentMatrices K r x).val = GeneralLinearGroupPoints.adelicEquiv K r x.val :=
  rfl

theorem continuous_kpBorelUnipotentMatrices : Continuous (kpBorelUnipotentMatrices K r) :=
  ((GeneralLinearGroupPoints.adelicHomeomorph K r).continuous.comp
    continuous_subtype_val).subtype_mk _

/-- The archimedean standard compact subgroup of the Kazhdan–Patterson statements is the
archimedean part of the standard maximal compact subgroup of `GL_r(𝔸)`. -/
theorem kpArchimedeanCompact_eq_comap_ofInfinite :
    kpArchimedeanCompact K r =
      (AdelicBlockEisensteinGeometry.standardCompactPoints K r).comap
        (ofInfinite K GLG).toMonoidHom :=
  (AdelicBlockEisensteinGeometry.standardCompactPoints_comap_ofInfinite K r).symm

end Borel

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "𝕜" => CommRingCat.of K
local notation "wt" => blockShapeWeight (BlockShape.singletons r)
local notation "pB" => blockParabolicHom (Fin r) 𝕜 wt
local notation "iUB" =>
  AdelicBlockEisensteinGeometry.blockUnipotentInclusion K (BlockShape.singletons r)

include hA in
theorem kpNumberFieldAdelicProjection_ker_pow_eq_one :
    ∀ z ∈ (kpNumberFieldAdelicProjection D).ker, z ^ n = 1 :=
  fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz

/-- The lift of the adelic unipotent radical of the Borel subgroup to the adelic cover: the
canonical homomorphic lift of the upper unitriangular adelic matrices. -/
def kpBorelUnipotentLift :
    parabolicUnipotentImage K pB iUB →* D.cocycle.Extension :=
  (Langlands.Covering.GenuineAutomorphic.borelUnipotentSplitting
      (kpNumberFieldAdelicProjection_ker_le_center D)
      (kpNumberFieldAdelicProjection_ker_pow_eq_one D hA) (Nat.pos_of_neZero n)
      (kpNumberFieldAdelicProjection_surjective D)).val.comp
    (kpBorelUnipotentMatrices K r)

theorem kpNumberFieldAdelicProjection_kpBorelUnipotentLift
    (u : parabolicUnipotentImage K pB iUB) :
    kpNumberFieldAdelicProjection D (kpBorelUnipotentLift D hA u) =
      GeneralLinearGroupPoints.adelicEquiv K r u.val :=
  (Langlands.Covering.GenuineAutomorphic.borelUnipotentSplitting
      (kpNumberFieldAdelicProjection_ker_le_center D)
      (kpNumberFieldAdelicProjection_ker_pow_eq_one D hA) (Nat.pos_of_neZero n)
      (kpNumberFieldAdelicProjection_surjective D)).property (kpBorelUnipotentMatrices K r u)

/-- A rational point of the adelic unipotent radical of the Borel subgroup comes from a rational
upper unitriangular matrix. -/
theorem rationalSubgroupEquiv_mem_upperUnipotent (u : parabolicUnipotentImage K pB iUB)
    (hu : (u : AdelicGroupPoints K (kpLinearScheme K r)) ∈
      AdelicGroupPoints.rationalSubgroup K (kpLinearScheme K r)) :
    RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r ⟨u, hu⟩ ∈ upperUnipotent r K := by
  have hmem := adelicEquiv_mem_upperUnipotent K r u.val u.property
  rw [← RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv K r ⟨u, hu⟩,
    Langlands.GeneralLinear.mem_upperUnipotent_iff] at hmem
  rw [Langlands.GeneralLinear.mem_upperUnipotent_iff]
  have hinj : Function.Injective
      (algebraMap K (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)) :=
    (algebraMap K (NumberField.AdeleRing (NumberField.RingOfIntegers K) K)).injective
  constructor
  · intro i j hji
    apply hinj
    rw [map_zero]
    exact hmem.1 i j hji
  · intro i
    apply hinj
    rw [map_one]
    exact hmem.2 i

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in Filter.cofinite,
    IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)

include hOpen hπ hσ in
/-- The lift of the adelic unipotent radical of the Borel subgroup is a unipotent lift for the
projection `kpCoverProjection D` and the rational lift given by `σ` (Mœglin–Waldspurger I.1.3 (3)):
it is continuous for the quotient topology of the cover, lies over the identity map, and agrees
with `σ` on the rational points. -/
theorem isUnipotentLift_kpBorelUnipotentLift :
    letI := D.adelicTopology
    IsUnipotentLift (kpCoverProjection D) (kpCoverRationalLift D σ)
      (parabolicUnipotentImage K pB iUB) (kpBorelUnipotentLift D hA) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  refine ⟨?_, ?_, ?_⟩
  · exact (Langlands.Covering.GenuineAutomorphic.continuous_borelUnipotentSplitting
      (Nat.pos_of_neZero n) (kpNumberFieldAdelicProjection_ker_le_center D)
      (kpNumberFieldAdelicProjection_ker_pow_eq_one D hA)
      (kpNumberFieldAdelicProjection_surjective D)
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)).comp
      (continuous_kpBorelUnipotentMatrices K r)
  · intro u
    change (GeneralLinearGroupPoints.adelicEquiv K r).symm
      (kpNumberFieldAdelicProjection D (kpBorelUnipotentLift D hA u)) = u
    rw [kpNumberFieldAdelicProjection_kpBorelUnipotentLift, MulEquiv.symm_apply_apply]
  · intro u hu
    let g₀ : upperUnipotent r K :=
      ⟨RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r ⟨u, hu⟩,
        rationalSubgroupEquiv_mem_upperUnipotent u hu⟩
    have hg₀ : kpBorelUnipotentMatrices K r u =
        Langlands.Covering.GenuineAutomorphic.rationalUpperUnipotent g₀ := by
      apply Subtype.ext
      rw [kpBorelUnipotentMatrices_val,
        Langlands.Covering.GenuineAutomorphic.rationalUpperUnipotent_val]
      exact (RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv K r ⟨u, hu⟩).symm
    change (Langlands.Covering.GenuineAutomorphic.borelUnipotentSplitting
      (kpNumberFieldAdelicProjection_ker_le_center D)
      (kpNumberFieldAdelicProjection_ker_pow_eq_one D hA) (Nat.pos_of_neZero n)
      (kpNumberFieldAdelicProjection_surjective D)).val (kpBorelUnipotentMatrices K r u) = _
    rw [hg₀, Langlands.Covering.GenuineAutomorphic.borelUnipotentSplitting_rational
      (U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)]
    rfl

end Cover

end Langlands.KazhdanPatterson
