import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance

/-!
# The Kazhdan–Patterson cover is a finite central covering

For an adelic cocycle datum `D` over the tame levels of `GL_r` over a number field `K`, with a
finite coefficient group `A`, local covers that are topological groups with local homeomorphic
projections, and lifted levels open at almost every place, the projection
`kpCoverProjection D` of the cover with its quotient topology `adelicTopology` onto the adelic
points of the group scheme `GL_r` is a finite central covering in the sense of
`Langlands.Covering.CentralCover.IsFiniteCentralCovering` (Mœglin–Waldspurger I.1.1). This is the
finiteness of the covering `G̃_𝔸 → G_𝔸` of Kazhdan–Patterson, p.107.
-/

noncomputable section

universe u w

open Filter Topology CategoryTheory AlgebraicGeometry
open Langlands.Global
open Langlands.Covering.CentralCover (IsFiniteCentralCovering)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

theorem kpCoverProjection_apply (x : D.cocycle.Extension) :
    kpCoverProjection D x =
      (GeneralLinearGroupPoints.adelicEquiv K r).symm (kpNumberFieldAdelicProjection D x) :=
  rfl

theorem kpCoverProjection_surjective : Function.Surjective (kpCoverProjection D) :=
  (GeneralLinearGroupPoints.adelicEquiv K r).symm.surjective.comp
    (kpNumberFieldAdelicProjection_surjective D)

/-- An element of the cover lies over the identity exactly when it is a coefficient. -/
theorem kpCoverProjection_eq_one_iff (x : D.cocycle.Extension) :
    kpCoverProjection D x = 1 ↔ x = inl D.cocycle x.left := by
  rw [kpCoverProjection_apply,
    map_eq_one_iff _ (GeneralLinearGroupPoints.adelicEquiv K r).symm.injective]
  exact kpNumberFieldAdelicProjection_eq_one_iff D x

theorem ker_kpCoverProjection_subset_range :
    ((kpCoverProjection D).ker : Set D.cocycle.Extension) ⊆ Set.range (inl D.cocycle) := by
  intro x hx
  exact ⟨x.left, ((kpCoverProjection_eq_one_iff D x).mp hx).symm⟩

/-- The kernel of the projection is central. -/
theorem ker_kpCoverProjection_le_center :
    (kpCoverProjection D).ker ≤ Subgroup.center D.cocycle.Extension := by
  intro x hx
  rw [(kpCoverProjection_eq_one_iff D x).mp hx]
  exact D.cocycle.inl_mem_center x.left

/-- The coefficient inclusion `inl`, as a homomorphism onto the kernel of the projection
(`kpCoverKernelCoefficient_surjective`). -/
def kpCoverKernelCoefficient : A →* (kpCoverProjection D).ker :=
  (inl D.cocycle).codRestrict (kpCoverProjection D).ker fun a =>
    (kpCoverProjection_eq_one_iff D (inl D.cocycle a)).mpr rfl

@[simp] theorem kpCoverKernelCoefficient_apply (a : A) :
    (kpCoverKernelCoefficient D a : D.cocycle.Extension) = inl D.cocycle a :=
  rfl

theorem kpCoverKernelCoefficient_injective : Function.Injective (kpCoverKernelCoefficient D) :=
  fun a b h => by
    simpa using congrArg (fun x : (kpCoverProjection D).ker =>
      (x : D.cocycle.Extension).left) h

theorem kpCoverKernelCoefficient_surjective :
    Function.Surjective (kpCoverKernelCoefficient D) := by
  rintro ⟨x, hx⟩
  exact ⟨x.left, Subtype.ext ((kpCoverProjection_eq_one_iff D x).mp hx).symm⟩

/-- The kernel of the projection is finite when the coefficient group is finite. -/
theorem ker_kpCoverProjection_finite [Finite A] :
    ((kpCoverProjection D).ker : Set D.cocycle.Extension).Finite :=
  (Set.finite_range (inl D.cocycle)).subset (ker_kpCoverProjection_subset_range D)

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (NormalizedTwoCocycle.Extension.projection (D.localCocycle v)))

include hOpen hπ

/-- In the quotient topology, the projection onto the adelic points of the scheme `GL_r` is a
local homeomorphism. -/
theorem kpCoverProjection_isLocalHomeomorph :
    @IsLocalHomeomorph _ _ D.adelicTopology _ (kpCoverProjection D) := by
  let := D.adelicTopology
  exact (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.toHomeomorph.isLocalHomeomorph.comp
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)

/-- In the quotient topology, the projection onto the adelic points of the scheme `GL_r` is a
covering map. -/
theorem kpCoverProjection_isCoveringMap :
    @IsCoveringMap _ _ D.adelicTopology _ (kpCoverProjection D) := by
  let := D.adelicTopology
  have : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  have hloc := kpCoverProjection_isLocalHomeomorph D hOpen hπ
  have hquot : IsQuotientMap (kpCoverProjection D) :=
    hloc.isOpenMap.isQuotientMap hloc.continuous (kpCoverProjection_surjective D)
  have himage : (kpCoverProjection D '' ((kpCoverProjection D).ker : Set D.cocycle.Extension)).Subsingleton := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (MonoidHom.mem_ker.mp hx).trans (MonoidHom.mem_ker.mp hy).symm
  have hdisc : IsDiscrete ((kpCoverProjection D).ker : Set D.cocycle.Extension) :=
    hloc.isLocalHomeomorphOn.isDiscrete_of_image himage.isDiscrete
  exact (hquot.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hdisc).isCoveringMap

/-- The Kazhdan–Patterson cover, with the quotient topology `adelicTopology`, is a finite central
covering of the adelic points of the group scheme `GL_r` (Mœglin–Waldspurger I.1.1;
Kazhdan–Patterson, p.107). -/
theorem isFiniteCentralCovering_kpCoverProjection [Finite A] :
    letI := D.adelicTopology
    IsFiniteCentralCovering (kpCoverProjection D) :=
  letI := D.adelicTopology
  { surjective := kpCoverProjection_surjective D
    isCoveringMap := kpCoverProjection_isCoveringMap D hOpen hπ
    finite_ker := ker_kpCoverProjection_finite D
    ker_le_center := ker_kpCoverProjection_le_center D }

end Langlands.KazhdanPatterson
