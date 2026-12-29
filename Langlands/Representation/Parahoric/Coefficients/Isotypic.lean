import Langlands.Representation.Parahoric.Coefficients.FiniteDimensional
import Langlands.Representation.Compact.FieldIsotypic
import Mathlib.Algebra.Module.Submodule.EqLocus

/-! # Transport of isotypic projectors through restriction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

open Compact.SmoothMaschke

section Projector
variable (hG : InvertibleProOrder k G) (T : S k G) (hT : T.IsIrreducible)

/-- The canonical isotypic projector as an endomorphism in the smooth category. -/
def typeProjector (N : S k G) : N ⟶ N := by
  letI := SmoothMaschke.isSemisimpleModule hG N.representation N.isSmooth
  letI : T.representation.IsIrreducible := hT
  exact ofHom (projector T.representation N.representation)

theorem typeProjector_natural {N N' : S k G} (f : N ⟶ N') :
    typeProjector hG T hT N ≫ f = f ≫ typeProjector hG T hT N' := by
  let := SmoothMaschke.isSemisimpleModule hG N.representation N.isSmooth
  let := SmoothMaschke.isSemisimpleModule hG N'.representation N'.isSmooth
  exact hom_ext fun x => projector_natural T.representation (hom f) x

theorem typeProjector_range (N : S k G) :
    (hom (typeProjector hG T hT N)).toLinearMap.range =
      ⨆ b : T.representation.IntertwiningMap N.representation, b.toLinearMap.range := by
  let := SmoothMaschke.isSemisimpleModule hG N.representation N.isSmooth
  rw [← toSubmodule_isotypic, ← range_projector]
  rfl

theorem typeProjector_fixes {N : S k G} (f : T ⟶ N) : f ≫ typeProjector hG T hT N = f := by
  let := SmoothMaschke.isSemisimpleModule hG N.representation N.isSmooth
  exact hom_ext fun x => projector_apply_intertwiner T.representation N.representation (hom f) x

theorem typeProjector_ext {N N' : S k G} {f g : N ⟶ N'} (h : ∀ b : T ⟶ N, b ≫ f = b ≫ g) :
    typeProjector hG T hT N ≫ f = typeProjector hG T hT N ≫ g := by
  have he : (hom (typeProjector hG T hT N)).toLinearMap.range ≤
      LinearMap.eqLocus (hom f).toLinearMap (hom g).toLinearMap := by
    rw [typeProjector_range]
    apply iSup_le
    rintro b _ ⟨x,rfl⟩
    exact congrArg (fun k : T ⟶ N' => hom k x) (h (ofHom b))
  exact hom_ext fun x => he ⟨x,rfl⟩

theorem typeProjector_idempotent (N : S k G) :
    typeProjector hG T hT N ≫ typeProjector hG T hT N = typeProjector hG T hT N := by
  refine (typeProjector_ext hG T hT (f := typeProjector hG T hT N) (g := 𝟙 N) ?_).trans
    (Category.comp_id _)
  intro b
  rw [typeProjector_fixes, Category.comp_id]

end Projector

variable [T2Space G] [TotallyDisconnectedSpace G]
variable {L : Type u} [Group L] [TopologicalSpace L] {ι : L →* G}
  (D : Pair ι) (hG : InvertibleProOrder k G)
variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hL : InvertibleProOrder k L)

/-- Restriction sends the `I M`-isotypic projector to the `M`-isotypic projector. -/
theorem res_typeProjector (h : D.IsProduct) (M : S k L) (hM : M.IsIrreducible) (N : S k G) :
    (res D hG).map (typeProjector hG ((ind D hG).obj M) (ind_irreducible D hG hL h M hM) N) =
      typeProjector hL M hM ((res D hG).obj N) := by
  let p := typeProjector hG ((ind D hG).obj M) (ind_irreducible D hG hL h M hM) N
  let q := typeProjector hL M hM ((res D hG).obj N)
  have hp : (res D hG).map p ≫ q = (res D hG).map p := by
    have hh : (res D hG).map p ≫ q = (res D hG).map p ≫ 𝟙 ((res D hG).obj N) := by
      apply ((rightAdj D hG hL).homEquiv _ _).injective
      rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
      apply typeProjector_ext
      intro b
      rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
      apply congrArg
      rw [Category.comp_id]
      apply (cancel_epi ((resIndIso D hG hL h).inv.app M)).mp
      rw [← Category.assoc]
      exact typeProjector_fixes hL M hM _
    exact hh.trans (Category.comp_id _)
  have hq : q ≫ (res D hG).map p = q ≫ 𝟙 _ := by
    apply typeProjector_ext
    intro a
    rw [Category.comp_id]
    obtain ⟨b,rfl⟩ := ((leftAdj D hG hL h).homEquiv M N).surjective a
    rw [← Adjunction.homEquiv_naturality_right]
    exact congrArg ((leftAdj D hG hL h).homEquiv M N)
      (typeProjector_fixes hG _ (ind_irreducible D hG hL h M hM) b)
  exact hp.symm.trans ((typeProjector_natural hL M hM ((res D hG).map p)).symm.trans
    (hq.trans (Category.comp_id _)))

/-- An equality of ordered averages on vectors, with no commutation between `U` and `V`. -/
theorem project_typeProjector (h : D.IsProduct) (M : S k L) (hM : M.IsIrreducible) (N : S k G)
    (x : N) : hom (project D hG N)
        (hom (typeProjector hG ((ind D hG).obj M) (ind_irreducible D hG hL h M hM) N) x) =
      hom (typeProjector hL M hM ((res D hG).obj N)) (hom (project D hG N) x) := by
  rw [project_natural D hG, res_typeProjector D hG hL h M hM]

/-- The same projector identity in the full finite-dimensional subcategory. -/
theorem fdRes_typeProjector (h : D.IsProduct) (M : FD k L) (hM : M.obj.IsIrreducible) (N : FD k G) :
    (fdRes D hG).map (ObjectProperty.homMk (typeProjector hG ((fdInd D hG hL h).obj M).obj
      (fdInd_irreducible D hG hL h M hM) N.obj) : N ⟶ N) =
    ObjectProperty.homMk (typeProjector hL M.obj hM ((fdRes D hG).obj N).obj) := by
  apply (finiteProperty k L).ι.map_injective
  exact res_typeProjector D hG hL h M.obj hM N.obj

end Langlands.Parahoric.Coefficients
