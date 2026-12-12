import Langlands.Covering.CentralCoverPullback
import Langlands.Global.AdelicGroupProduct
import Langlands.Representation.RealReductive.FiniteCover

/-! # The restriction of a finite central adelic cover to the infinite factor -/

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

/-- Pulling a finite central adelic cover back along the inclusion of the infinite factor
gives a finite central cover of the infinite point group. -/
def CoverArchimedeanRestrictionStatement
    (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    {E : Type v} [Group E] [TopologicalSpace E] (π : E →* AdelicGroupPoints F G) : Prop :=
  IsFiniteCentralCovering π →
    RealReductive.IsFiniteCentralCover
      (coverPullbackProjection π (AdelicGroupPoints.ofInfinite F G).toMonoidHom)

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] (π : E →* AdelicGroupPoints F G)

local notation "j" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.ofInfinite F G)
local notation "p" => coverPullbackProjection π j
local notation "q" => coverPullbackToAmbient π j

/-- The pullback has a local homeomorphism as projection and a finite central kernel. -/
theorem coverArchimedeanRestriction : CoverArchimedeanRestrictionStatement F G π := by
  intro hπ
  have hcover : IsCoveringMap p :=
    CoveringFibreProduct.isCoveringMap_projection hπ.isCoveringMap
      (AdelicGroupPoints.ofInfinite F G).continuous
  have hker {x : CoverPullback π j} (hx : x ∈ MonoidHom.ker p) : q x ∈ π.ker := by
    change p x = 1 at hx
    change π (q x) = 1
    rw [coverPullback_commutes, hx, map_one]
  refine ⟨?_, hcover.isLocalHomeomorph, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := hπ.surjective (j x)
    exact ⟨⟨(y, x), hy⟩, rfl⟩
  · let ambientKernel : MonoidHom.ker p → π.ker := fun x => ⟨q x.val, hker x.property⟩
    let : Finite π.ker := hπ.finite_ker.to_subtype
    refine Set.finite_coe_iff.mp (Finite.of_injective ambientKernel fun x y hxy => ?_)
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val hxy) (x.property.trans y.property.symm)
  · intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hcomm := Subgroup.mem_center_iff.mp (hπ.ker_le_center (hker hx)) (q y)
    have hxInfinite : x.val.2 = 1 := hx
    apply Subtype.ext
    exact Prod.ext hcomm (by
      change y.val.2 * x.val.2 = x.val.2 * y.val.2
      rw [hxInfinite, mul_one, one_mul])

end Langlands.Covering.CentralCover
