import Langlands.Representation.Parahoric.Coefficients.Isotypic

/-! # Isotypic projectors between subgroup averages on the ambient module -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G L : Type u} [Group G] [Group L]
  [TopologicalSpace G] [TopologicalSpace L] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] {ι : L →* G}
  (D : Pair ι) (hG : InvertibleProOrder k G)

/-- If the simple type `T` has zero restriction, averaging kills the entire
`T`-isotypic part, even when the ambient module is infinite-dimensional. -/
theorem avg_typeProjector_avg_zero (T : S k G) (hT : T.IsIrreducible)
    [Subsingleton ((res D hG).obj T)] (N : S k G) (x : N) :
    avg hG N D.U (hom (typeProjector hG T hT N) (avg hG N D.V x)) = 0 := by
  rw [avg_natural hG D.V (hom (typeProjector hG T hT N))]
  have h : (hom (typeProjector hG T hT N)).toLinearMap.range ≤
      LinearMap.ker ((avg hG N D.U).comp (avg hG N D.V)) := by
    rw [typeProjector_range]
    apply iSup_le
    rintro f _ ⟨y, rfl⟩
    have he := project_natural D hG (ofHom f) y
    rw [Subsingleton.elim (α := (res D hG).obj T) (hom (project D hG T) y) 0, map_zero] at he
    exact congrArg Subtype.val he
  exact h ⟨x,rfl⟩

variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hL : InvertibleProOrder k L)

/-- Between `e_U` and `e_V`, projection to the induced type agrees with projection
to the original type on the ordinary pullback to `L`. -/
theorem avg_ind_typeProjector_avg (h : D.IsProduct) (M : S k L) (hM : M.IsIrreducible)
    (N : S k G) (x : N) :
    avg hG N D.U (hom (typeProjector hG ((ind D hG).obj M)
      (ind_irreducible D hG hL h M hM) N) (avg hG N D.V x)) =
    avg hG N D.U (hom (typeProjector hL M hM ((pull ι D.cont).obj N)) (avg hG N D.V x)) := by
  let X := (pull ι D.cont).obj N
  let a : X ⟶ X := ofHom
    { toLinearMap := avg hG N D.V
      isIntertwining' l := LinearMap.ext (avg_normalizer hG N D.V (D.normV l)) }
  have hv := congrArg (fun f : X ⟶ X => hom f x) (typeProjector_natural hL M hM a)
  change avg hG N D.V (hom (typeProjector hL M hM X) x) =
    hom (typeProjector hL M hM X) (avg hG N D.V x) at hv
  have he := congrArg (fun f : X ⟶ (res D hG).obj N => hom f x)
    (typeProjector_natural hL M hM (project D hG N))
  rw [avg_natural hG D.V (hom (typeProjector hG _ _ N)), ← hv]
  exact congrArg Subtype.val ((project_typeProjector D hG hL h M hM N x).trans he.symm)

/-- For a simple `T` with nonzero restriction, the two ambient operators agree
with the canonical projector normalization. -/
theorem avg_typeProjector_avg (h : D.IsProduct) (T : S k G) (hT : T.IsIrreducible)
    [Nontrivial ((res D hG).obj T)] (N : S k G) (x : N) :
    avg hG N D.U (hom (typeProjector hG T hT N) (avg hG N D.V x)) =
    avg hG N D.U (hom (typeProjector hL ((res D hG).obj T)
      (res_irreducible D hG hL h T hT) ((pull ι D.cont).obj N)) (avg hG N D.V x)) := by
  let M := (res D hG).obj T
  have hM := res_irreducible D hG hL h T hT
  have he : typeProjector hG T hT N =
      typeProjector hG ((ind D hG).obj M) (ind_irreducible D hG hL h M hM) N := by
    let := SmoothMaschke.isSemisimpleModule hG N.representation N.isSmooth
    let : ((ind D hG).obj M).representation.IsIrreducible := ind_irreducible D hG hL h M hM
    exact congrArg ofHom (SmoothMaschke.projector_eq_of_equiv T.representation N.representation
      ((ind D hG).obj M).representation (equivOfIso (recoveryIso D hG hL h T hT).symm))
  rw [he]
  exact avg_ind_typeProjector_avg D hG hL h M hM N x

end Langlands.Parahoric.Coefficients
