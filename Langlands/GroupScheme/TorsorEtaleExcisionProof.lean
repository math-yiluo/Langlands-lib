import Langlands.GroupScheme.TorsorExcisionEvaluation
import Langlands.GroupScheme.TorsorExcisionFull

/-! # Étale excision for torsors under an open subgroup of an affine group scheme -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor
namespace Excision

variable {S : Scheme.{u}} {G H : GroupScheme S} {U K D T X : Over S} {i : K ⟶ U} {j : K ⟶ D}
    {A B : Patch G i j}

/-- Preservation of the point relation implies the overlap diagram for patch morphisms. -/
lemma comm_of_rel (s : Square i j) (f : A.P ⟶ B.P) (g : A.Q ⟶ B.Q)
    (h : ∀ {T : Over S} (p : T ⟶ total A.P) (q : T ⟶ total A.Q),
      Rel A p q → Rel B (p ≫ push f) (q ≫ push g)) :
    (reindex G i).map f ≫ B.e = A.e ≫ (reindex G j).map g := by
  obtain ⟨z,hp,hq⟩ := h (proj A.P i) (push A.e ≫ proj A.Q j)
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  have hz : z = push ((reindex G i).map f) := by
    apply proj_ext B.P i
    · rw [hp, push_proj]
    · apply k_ext s
      have e := congrArg (fun t => t ≫ π B.Q) hq
      simpa only [Category.assoc, proj_π, push_π_assoc, push_π] using e
  apply hom_ext_projection G j
  have e : push ((reindex G i).map f ≫ B.e) ≫ proj B.Q j =
      push (A.e ≫ (reindex G j).map g) ≫ proj B.Q j := by
    rw [push_comp, push_comp, Category.assoc, Category.assoc, push_proj, ← hz, hq, Category.assoc]
  exact congrArg (fun t => t.left) e

lemma original_eq (M : FppfTorsor G)
    (p : T ⟶ total (M.pullback U.hom)) (q : T ⟶ total (M.pullback D.hom))
    (h : Rel ((restrictPatch G i j).obj M) p q) : p ≫ original M.X U = q ≫ original M.X D := by
  obtain ⟨z,hp,hq⟩ := h
  have he : push ((restrictPatch G i j).obj M).e ≫ proj (M.pullback D.hom) j ≫ original M.X D =
      proj (M.pullback U.hom) i ≫ original M.X U :=
    Over.OverMorphism.ext (restrictPatch_e_fst (i := i) (j := j) M)
  rw [← hp, ← hq, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (fun t => z ≫ t) he.symm

variable (s : Square i j) (E : (families B).RepresentableBy X)
    [Flat X.hom] [LocallyOfFinitePresentation X.hom] [Surjective X.hom]

/-- The two evaluation isomorphisms evaluate the same family on the overlap. -/
def patchArrow : (restrictPatch G i j).obj (realized s E) ⟶ B where
  f := (legP s B).arrow s E
  g := (legQ s B).arrow s E
  comm := by
    apply comm_of_rel s
    intro T p q h
    have e : p ≫ original X U = q ≫ original X D := original_eq (realized s E) p q h
    change Rel B (p ≫ (Over.map U.hom).map ((legP s B).map E))
      (q ≫ (Over.map D.hom).map ((legQ s B).map E))
    rw [Leg.map_eval, Leg.map_eval]
    erw [e]
    exact Family.rel (E.homEquiv (q ≫ original X D)) (𝟙 _) _ _

lemma essSurj (emb : G ⟶ H) [IsOpenImmersion emb.hom.hom.left] [IsAffineHom H.X.hom]
    (s : Square i j) : (restrictPatch G i j).EssSurj where
  mem_essImage B := by
    obtain ⟨X,⟨E⟩⟩ := represent s B emb
    have : Flat X.hom := descend s E (@Flat) B.P.flat B.Q.flat
    have : LocallyOfFinitePresentation X.hom :=
      descend s E (@LocallyOfFinitePresentation) B.P.lfp B.Q.lfp
    have : Surjective X.hom := descend s E (@Surjective) B.P.surjective B.Q.surjective
    exact ⟨realized s E, ⟨asIso (patchArrow s E)⟩⟩

end Excision

theorem etaleExcisionStatement : EtaleExcisionStatement.{u} := by
  intro S G H emb hEmb hH U D K i j hU hD hPB hIso
  let s : Excision.Square i j := ⟨hU,hD,hPB,hIso⟩
  exact ⟨Excision.faithful G s, Excision.full G s, Excision.essSurj emb s⟩

end Langlands.GroupScheme.FppfTorsor
