import Langlands.Covering.CentralCoverAutomorphicForms
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.GroupTheory.CoveringBaseChange

/-! # Pullback of a finite central adelic covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints

section Group

variable {E H B : Type*} [Group E] [Group H] [Group B]
  (π : E →* B) (j : H →* B)

/-- The fibre product subgroup of the covering group and the new base. -/
def coverPullbackSubgroup : Subgroup (E × H) :=
  (π.comp (MonoidHom.fst E H)).eqLocus (j.comp (MonoidHom.snd E H))

/-- The pullback carries the group and topology induced by the product. -/
abbrev CoverPullback := ↥(coverPullbackSubgroup π j)

/-- The covering projection to the new base. -/
def coverPullbackProjection : CoverPullback π j →* H :=
  (MonoidHom.snd E H).comp (coverPullbackSubgroup π j).subtype

/-- The homomorphism from the pullback to the ambient covering group. -/
def coverPullbackToAmbient : CoverPullback π j →* E :=
  (MonoidHom.fst E H).comp (coverPullbackSubgroup π j).subtype

@[simp]
theorem coverPullback_commutes (x : CoverPullback π j) :
    π (coverPullbackToAmbient π j x) = j (coverPullbackProjection π j x) := x.property

variable [TopologicalSpace E] [TopologicalSpace H]

theorem continuous_coverPullbackToAmbient : Continuous (coverPullbackToAmbient π j) :=
  continuous_fst.comp continuous_subtype_val

end Group

section Adelic

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E} (q : H ⟶ G)

local notation "j" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F H G q)
local notation "A" => coverPullbackToAmbient π j
local notation "p" => coverPullbackProjection π j

/-- Restriction of the adelic homomorphism to the principal subgroups. -/
def coverPullbackRationalMap : rationalSubgroup F H →* rationalSubgroup F G :=
  (MonoidHom.comp j (rationalSubgroup F H).subtype).codRestrict (rationalSubgroup F G) (by
    rintro ⟨_, a, rfl⟩
    exact ⟨H.affinePointsTarget q (CommAlgCat.of F F) a,
      DFunLike.congr_fun (rational_naturality F H q) a⟩)

/-- The rational splitting pulled back along the morphism of algebraic groups. -/
def coverPullbackRationalLift (hσ : IsRationalLift π σ) :
    rationalSubgroup F H →* CoverPullback π j :=
  ((σ.comp (coverPullbackRationalMap q)).prod (rationalSubgroup F H).subtype).codRestrict
    (coverPullbackSubgroup π j) (fun a => hσ (coverPullbackRationalMap q a))

omit [TopologicalSpace E] in
theorem isRationalLift_coverPullback (hσ : IsRationalLift π σ) :
    IsRationalLift p (coverPullbackRationalLift q hσ) := fun _ => rfl

omit [TopologicalSpace E] in
@[simp]
theorem coverPullbackToAmbient_rationalLift (hσ : IsRationalLift π σ) (a : rationalSubgroup F H) :
    A (coverPullbackRationalLift q hσ a) = σ (coverPullbackRationalMap q a) := rfl

/-- Pulling a finite central covering back along an adelic group homomorphism preserves all
the covering axioms. The kernel consists of the same ambient kernel with new base coordinate one. -/
def CoverPullbackStatement : Prop :=
  IsFiniteCentralCovering π → IsFiniteCentralCovering p

theorem coverPullback : CoverPullbackStatement (π := π) q := by
  intro hπ
  have hker {x : CoverPullback π j} (hx : x ∈ MonoidHom.ker p) : A x ∈ π.ker := by
    change p x = 1 at hx
    change π (A x) = 1
    rw [coverPullback_commutes, hx, map_one]
  refine ⟨?_, CoveringFibreProduct.isCoveringMap_projection hπ.isCoveringMap
    (AdelicGroupPoints.map F H G q).continuous, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := hπ.surjective (j x)
    exact ⟨⟨(y, x), hy⟩, rfl⟩
  · let k : MonoidHom.ker p → π.ker := fun x => ⟨A x.val, hker x.property⟩
    let : Finite π.ker := hπ.finite_ker.to_subtype
    refine Set.finite_coe_iff.mp (Finite.of_injective k fun x y hxy => ?_)
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (congrArg Subtype.val hxy) ?_
    exact x.property.trans y.property.symm
  · intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    have h₁ := Subgroup.mem_center_iff.mp (hπ.ker_le_center (hker hx)) (A y)
    have h₂ : x.val.2 = 1 := hx
    apply Subtype.ext
    exact Prod.ext h₁ (by change y.val.2 * x.val.2 = x.val.2 * y.val.2; rw [h₂, mul_one, one_mul])

end Adelic

end Langlands.Covering.CentralCover
