import Langlands.AlgebraicGeometry.AlgebraicSpace.RelativeHelpers
import Mathlib.Algebra.Category.Grp.Basic

/-! # Translations by sections of a presheaf of groups -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AlgebraicSpace.GroupSpaceTranslation

variable {S : Scheme.{u}}

/-- The base itself, viewed as a test scheme. -/
abbrev baseTest (S : Scheme.{u}) : Over S := Over.mk (𝟙 S)

/-- The unique map from a test scheme to the base test. -/
abbrev toBaseTest (T : Over S) : T ⟶ baseTest S := Over.homMk T.hom

private theorem comp_toBaseTest {T U : Over S} (f : T ⟶ U) :
    f ≫ toBaseTest U = toBaseTest T :=
  Over.OverMorphism.ext (Over.w f)

variable {G : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1}}

private def restrictSection (g : G.obj (op (baseTest S))) (T : (Over S)ᵒᵖ) : G.obj T :=
  G.map (toBaseTest T.unop).op g

private theorem restrictSection_natural (g : G.obj (op (baseTest S))) {T U : (Over S)ᵒᵖ}
    (f : T ⟶ U) : G.map f (restrictSection g T) = restrictSection g U := by
  have hf : (toBaseTest T.unop).op ≫ f = (toBaseTest U.unop).op :=
    Quiver.Hom.unop_inj (comp_toBaseTest f.unop)
  simp only [restrictSection, ← G.map_comp_apply, hf]

private def underlyingTranslation (g : G.obj (op (baseTest S))) :
    (G ⋙ forget GrpCat.{u + 1}) ⟶ G ⋙ forget GrpCat.{u + 1} where
  app T := TypeCat.ofHom fun (x : G.obj T) => restrictSection g T * x
  naturality {T U} f := by
    ext x
    change (↑(G.obj T) : Type (u + 1)) at x
    change restrictSection g U * G.map f x = G.map f (restrictSection g T * x)
    rw [map_mul, restrictSection_natural]

/-- A global section acts on the underlying presheaf by left translation. -/
def leftTranslateIso {F : Presheaf S} (e : G ⋙ forget GrpCat.{u + 1} ≅ F)
    (g : G.obj (op (baseTest S))) : F ≅ F :=
  e.symm ≪≫
    { hom := underlyingTranslation g
      inv := underlyingTranslation g⁻¹
      hom_inv_id := by
        ext T x
        change (↑(G.obj T) : Type (u + 1)) at x
        change restrictSection g⁻¹ T * (restrictSection g T * x) = x
        simp [restrictSection, ← mul_assoc]
      inv_hom_id := by
        ext T x
        change (↑(G.obj T) : Type (u + 1)) at x
        change restrictSection g T * (restrictSection g⁻¹ T * x) = x
        simp [restrictSection, ← mul_assoc] } ≪≫
    e

/-- The translate by the quotient of two global sections takes the restriction
of the first to the restriction of the second. -/
theorem leftTranslateIso_restrict_sections {F : Presheaf S}
    (e : G ⋙ forget GrpCat.{u + 1} ≅ F)
    (p q : F.obj (op (baseTest S))) (T : Over S) :
    ∃ g : G.obj (op (baseTest S)),
      (leftTranslateIso e g).hom.app (op T) (F.map (toBaseTest T).op p) =
        F.map (toBaseTest T).op q := by
  let c : G.obj (op (baseTest S)) := e.inv.app _ p
  let d : G.obj (op (baseTest S)) := e.inv.app _ q
  refine ⟨d * c⁻¹, ?_⟩
  let r := (toBaseTest T).op
  let eT : F.obj (op T) → G.obj (op T) := fun x => e.inv.app (op T) x
  have he : eT (F.map r p) = G.map r c :=
    ConcreteCategory.congr_hom (e.inv.naturality r) p
  change e.hom.app (op T) (G.map r (d * c⁻¹) * eT (F.map r p)) =
    F.map r q
  rw [he, ← map_mul]
  have hdc : d * c⁻¹ * c = d := by simp [mul_assoc]
  rw [hdc]
  have hd : e.hom.app (op (baseTest S)) d = q :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op (baseTest S))) q
  rw [← hd]
  exact ConcreteCategory.congr_hom (e.hom.naturality r) d

/-- If the restrictions of two global atlas points are given, an open scheme
chart containing the first restriction translates to a chart containing the second. -/
theorem exists_translated_chart {F : Presheaf S} (e : G ⋙ forget GrpCat.{u + 1} ≅ F)
    {U V T : Over S} (a : (schemeYoneda S).obj U ⟶ F)
    (b : (schemeYoneda S).obj V ⟶ F) (hb : IsOpenImmersion b)
    (p q : baseTest S ⟶ U) (v : T ⟶ V)
    (hp : (schemeYoneda S).map v ≫ b =
      (schemeYoneda S).map (toBaseTest T ≫ p) ≫ a) :
    ∃ b' : (schemeYoneda S).obj V ⟶ F, IsOpenImmersion b' ∧
      (schemeYoneda S).map v ≫ b' = (schemeYoneda S).map (toBaseTest T ≫ q) ≫ a := by
  let Y := schemeYoneda S
  obtain ⟨g, hg⟩ := leftTranslateIso_restrict_sections e
    (uliftYonedaEquiv (Y.map p ≫ a)) (uliftYonedaEquiv (Y.map q ≫ a)) T
  let τ := leftTranslateIso e g
  refine ⟨b ≫ τ.hom, hb.comp_iso τ, ?_⟩
  rw [← Category.assoc, hp, Functor.map_comp_assoc, Functor.map_comp_assoc]
  apply uliftYonedaEquiv.injective
  rw [uliftYonedaEquiv_comp]
  have he (r : baseTest S ⟶ U) : F.map (toBaseTest T).op (uliftYonedaEquiv (Y.map r ≫ a)) =
      uliftYonedaEquiv (Y.map (toBaseTest T) ≫ Y.map r ≫ a) :=
    uliftYonedaEquiv_naturality (Y.map r ≫ a) (toBaseTest T).op
  simpa only [he, τ] using hg

/-- An atlas of an actual group presheaf has a point above the image of
every point of a test scheme. -/
theorem exists_atlas_point_above {F : Presheaf S} (e : G ⋙ forget GrpCat.{u + 1} ≅ F)
    {U T : Over S} (a : (schemeYoneda S).obj U ⟶ F) (ha : IsEtale a)
    (hs : IsSurjective a) (t : T.left) : ∃ w : U.left, U.hom w = T.hom t := by
  let b : (schemeYoneda S).obj T ⟶ F := uliftYonedaEquiv.symm (e.hom.app (op T) 1)
  let P := ha.rep.pullback b
  let p : P ⟶ U := ha.rep.fst' b
  let q : P ⟶ T := ha.rep.snd b
  have hq : Surjective q.left := hs.projection b _ q (ha.rep.isPullback' b)
  obtain ⟨z, hz⟩ := hq.surj t
  refine ⟨p.left z, ?_⟩
  change (p.left ≫ U.hom) z = _
  rw [Over.w p, ← Over.w q, Scheme.Hom.comp_apply, hz]

end Langlands.AlgebraicGeometry.AlgebraicSpace.GroupSpaceTranslation
