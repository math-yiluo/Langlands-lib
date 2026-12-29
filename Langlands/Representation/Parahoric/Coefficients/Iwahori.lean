import Langlands.Representation.Parahoric.Coefficients.AmbientProjector
import Langlands.Representation.Parahoric.Level

/-! # Smooth and finite-dimensional functors for an Iwahori decomposition -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Parahoric.Iwahori

open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G : Type u} [Group G] [TopologicalSpace G]
  [CompactSpace G] (I : Iwahori G)

/-- The closed middle factor of a compact group is compact. -/
theorem compactSpaceL : CompactSpace I.L := isCompact_iff_compactSpace.mp I.isClosed_L.isCompact

attribute [local instance] compactSpaceL

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  (hG : InvertibleProOrder k G)

/-- The map to the restriction image uses the normalized averages of the two
closed subgroups, in the order `e_U e_V`. -/
theorem project_val (N : Coefficients.S k G) (x : N) :
    (hom (Coefficients.project I.pair hG N) x).val =
      normalizedAverage N.representation N.isSmooth I.U I.isClosed_U.isCompact (hG.subgroup _)
        (normalizedAverage N.representation N.isSmooth I.V I.isClosed_V.isCompact
          (hG.subgroup _) x) := by
  rw [← Coefficients.avg_closed hG N I.U I.isClosed_U,
    ← Coefficients.avg_closed hG N I.V I.isClosed_V]
  rfl

/-- The ordered product restricts to an automorphism of its image. -/
abbrev resAut : Coefficients.res I.pair hG ≅ Coefficients.res I.pair hG :=
  Coefficients.resAut I.pair hG I.isProduct

/-- Exchange the order of the two averages on restriction. -/
abbrev swapRes : Coefficients.res I.pair hG ≅ Coefficients.res (Coefficients.swap I.pair) hG :=
  Coefficients.swapRes I.pair hG I.isProduct

/-- Exchange the order of the two subgroups on induction. -/
abbrev swapInd : Coefficients.ind I.pair hG ≅ Coefficients.ind (Coefficients.swap I.pair) hG :=
  Coefficients.swapInd I.pair hG (hG.subgroup I.L) I.isProduct

/-- Induction as the right adjoint of restriction. -/
abbrev rightAdj : Coefficients.res I.pair hG ⊣ Coefficients.ind I.pair hG :=
  Coefficients.rightAdj I.pair hG (hG.subgroup I.L)

/-- Induction as the left adjoint of restriction. -/
abbrev leftAdj : Coefficients.ind I.pair hG ⊣ Coefficients.res I.pair hG :=
  Coefficients.leftAdj I.pair hG (hG.subgroup I.L) I.isProduct

/-- The left unit and right counit give the two directions of this isomorphism. -/
abbrev unitIso : 𝟭 (Coefficients.S k I.L) ≅ Coefficients.ind I.pair hG ⋙ Coefficients.res I.pair hG :=
  (Coefficients.resIndIso I.pair hG (hG.subgroup I.L) I.isProduct).symm

theorem unitIso_hom : (I.unitIso hG).hom = (I.leftAdj hG).unit := rfl

theorem unitIso_inv : (I.unitIso hG).inv = (I.rightAdj hG).counit :=
  Coefficients.resIndIso_hom I.pair hG (hG.subgroup I.L) I.isProduct

theorem ind_irreducible (M : Coefficients.S k I.L) (hM : M.IsIrreducible) :
    ((Coefficients.ind I.pair hG).obj M).IsIrreducible :=
  Coefficients.ind_irreducible I.pair hG (hG.subgroup I.L) I.isProduct M hM

theorem res_simple_or_zero (N : Coefficients.S k G) (hN : N.IsIrreducible) :
    Subsingleton ((Coefficients.res I.pair hG).obj N) ∨
      (((Coefficients.res I.pair hG).obj N).IsIrreducible ∧ IsIso ((I.leftAdj hG).counit.app N)) :=
  Coefficients.res_simple_or_zero I.pair hG (hG.subgroup I.L) I.isProduct N hN

/-- Induction on the finite-dimensional full subcategory. -/
abbrev fdInd : Coefficients.FD k I.L ⥤ Coefficients.FD k G :=
  Coefficients.fdInd I.pair hG (hG.subgroup I.L) I.isProduct

/-- The right adjunction on finite-dimensional modules. -/
abbrev fdRightAdj : Coefficients.fdRes I.pair hG ⊣ I.fdInd hG :=
  Coefficients.fdRightAdj I.pair hG (hG.subgroup I.L) I.isProduct

/-- The left adjunction on finite-dimensional modules. -/
abbrev fdLeftAdj : I.fdInd hG ⊣ Coefficients.fdRes I.pair hG :=
  Coefficients.fdLeftAdj I.pair hG (hG.subgroup I.L) I.isProduct

/-- The unit isomorphism on finite-dimensional modules. -/
abbrev fdUnitIso : 𝟭 (Coefficients.FD k I.L) ≅ I.fdInd hG ⋙ Coefficients.fdRes I.pair hG :=
  Coefficients.fdUnitIso I.pair hG (hG.subgroup I.L) I.isProduct

theorem fdInd_irreducible (M : Coefficients.FD k I.L) (hM : M.obj.IsIrreducible) :
    ((I.fdInd hG).obj M).obj.IsIrreducible :=
  I.ind_irreducible hG M.obj hM

theorem fdRes_simple_or_zero (N : Coefficients.FD k G) (hN : N.obj.IsIrreducible) :
    Subsingleton ((Coefficients.fdRes I.pair hG).obj N).obj ∨
      (((Coefficients.fdRes I.pair hG).obj N).obj.IsIrreducible ∧
        IsIso ((I.fdLeftAdj hG).counit.app N)) :=
  Coefficients.fdRes_simple_or_zero I.pair hG (hG.subgroup I.L) I.isProduct N hN

/-- Restriction intertwines the two isotypic projectors. -/
theorem res_typeProjector (M : Coefficients.S k I.L) (hM : M.IsIrreducible)
    (N : Coefficients.S k G) :
    (Coefficients.res I.pair hG).map (Coefficients.typeProjector hG
      ((Coefficients.ind I.pair hG).obj M) (I.ind_irreducible hG M hM) N) =
    Coefficients.typeProjector (hG.subgroup I.L) M hM ((Coefficients.res I.pair hG).obj N) :=
  Coefficients.res_typeProjector I.pair hG (hG.subgroup I.L) I.isProduct M hM N

/-- The ambient version for a simple type whose restriction is nonzero. -/
theorem avg_typeProjector_avg (T : Coefficients.S k G) (hT : T.IsIrreducible)
    [Nontrivial ((Coefficients.res I.pair hG).obj T)] (N : Coefficients.S k G) (x : N) :
    Coefficients.avg hG N I.U (hom (Coefficients.typeProjector hG T hT N)
      (Coefficients.avg hG N I.V x)) =
    Coefficients.avg hG N I.U (hom (Coefficients.typeProjector (hG.subgroup I.L)
      ((Coefficients.res I.pair hG).obj T)
      (Coefficients.res_irreducible I.pair hG (hG.subgroup I.L) I.isProduct T hT)
      ((Coefficients.pull I.L.subtype I.pair.cont).obj N)) (Coefficients.avg hG N I.V x)) :=
  Coefficients.avg_typeProjector_avg I.pair hG (hG.subgroup I.L) I.isProduct T hT N x

end Langlands.Parahoric.Iwahori
