import Langlands.Representation.Parahoric.Irreducible
import Langlands.Representation.Compact.LocallyFiniteIsotypicProjection
import Mathlib.Algebra.Module.Submodule.EqLocus

/-! # Transport of isotypic projections through restriction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric

open CategoryTheory SmoothRep KFiniteDual.IsotypicProjection
universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

section Projector
variable (T : S G) (hT : T.IsIrreducible)

local instance semisimple (X : S G) :
    IsSemisimpleModule (MonoidAlgebra ℂ G) X.representation.asModule :=
  (Renard.CompactRepresentation.compactGroupSmoothRepresentation G X).2.2.1

/-- The canonical isotypic projector on the smooth category. -/
def typeProjector (T : S G) (hT : T.IsIrreducible) (N : S G) : N ⟶ N :=
  ofHom (intertwiner T.representation N.representation)

theorem typeProjector_natural {N N' : S G} (f : N ⟶ N') :
    typeProjector T hT N ≫ f = f ≫ typeProjector T hT N' :=
  hom_ext fun x => intertwiner_natural T.representation (hom f) x

theorem typeProjector_range (N : S G) :
    (hom (typeProjector T hT N)).toLinearMap.range =
      CompactSplitting.isotypicPart T.representation N.representation :=
  intertwiner_range T.representation N.representation

theorem typeProjector_fixes {N : S G} (f : T ⟶ N) : f ≫ typeProjector T hT N = f := by
  apply hom_ext
  intro x
  have hx : hom f x ∈ (hom (typeProjector T hT N)).toLinearMap.range := by
    rw [typeProjector_range, CompactSplitting.isotypicPart]
    exact (le_iSup (fun g : T.representation.IntertwiningMap N.representation =>
      g.toLinearMap.range) (hom f)) ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hx
  change hom (typeProjector T hT N) (hom f x) = hom f x
  rw [← hy]
  exact LinearMap.congr_fun (intertwiner_idempotent T.representation N.representation).eq y

theorem typeProjector_ext {N N' : S G} {f g : N ⟶ N'} (h : ∀ b : T ⟶ N, b ≫ f = b ≫ g) :
    typeProjector T hT N ≫ f = typeProjector T hT N ≫ g := by
  have he : (hom (typeProjector T hT N)).toLinearMap.range ≤
      LinearMap.eqLocus (hom f).toLinearMap (hom g).toLinearMap := by
    rw [typeProjector_range, CompactSplitting.isotypicPart]
    apply iSup_le
    rintro b _ ⟨x,rfl⟩
    exact congrArg (fun k : T ⟶ N' => hom k x) (h (ofHom b))
  exact hom_ext fun x => he ⟨x,rfl⟩

end Projector

namespace Pair
variable {L : Type u} [Group L] [TopologicalSpace L] {ι : L →* G} (D : Pair ι)
  [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]

/-- Restriction sends the `I M`-isotypic projector to the `M`-isotypic projector. -/
theorem res_typeProjector (h : D.IsProduct) (M : S L) (hM : M.IsIrreducible) (N : S G) :
    D.res.map (typeProjector (D.ind.obj M) (D.ind_irreducible h M hM) N) =
      typeProjector M hM (D.res.obj N) := by
  let p := typeProjector (D.ind.obj M) (D.ind_irreducible h M hM) N
  let q := typeProjector M hM (D.res.obj N)
  have hp : D.res.map p ≫ q = D.res.map p := by
    have hh : D.res.map p ≫ q = D.res.map p ≫ 𝟙 (D.res.obj N) := by
      apply (D.rightAdj.homEquiv _ _).injective
      rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
      apply typeProjector_ext
      intro b
      rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
      apply congrArg
      rw [Category.comp_id]
      apply (cancel_epi ((D.resIndIso h).inv.app M)).mp
      rw [← Category.assoc]
      exact typeProjector_fixes M hM _
    exact hh.trans (Category.comp_id _)
  have hq : q ≫ D.res.map p = q ≫ 𝟙 _ := by
    apply typeProjector_ext
    intro a
    rw [Category.comp_id]
    obtain ⟨b,rfl⟩ := ((D.leftAdj h).homEquiv M N).surjective a
    rw [← Adjunction.homEquiv_naturality_right]
    exact congrArg ((D.leftAdj h).homEquiv M N)
      (typeProjector_fixes _ (D.ind_irreducible h M hM) b)
  exact hp.symm.trans ((typeProjector_natural M hM (D.res.map p)).symm.trans
    (hq.trans (Category.comp_id _)))

/-- An equality of ordered averages on vectors, with no commutation between `U` and `V`. -/
theorem project_typeProjector (h : D.IsProduct) (M : S L) (hM : M.IsIrreducible) (N : S G)
    (x : N) : hom (D.project N)
        (hom (typeProjector (D.ind.obj M) (D.ind_irreducible h M hM) N) x) =
      hom (typeProjector M hM (D.res.obj N)) (hom (D.project N) x) := by
  rw [D.project_natural, D.res_typeProjector h M hM]

end Pair
end Langlands.Parahoric
