import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Product
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Translations

/-! # Comparing translations on normalization families -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme (SchemeAction)

universe u

noncomputable section
namespace Langlands.AlgebraicGeometry.RelativeLift

variable {A Y X S T D : Scheme.{u}} {a : S ⟶ A} {b : T ⟶ A} {r : D ⟶ A}
  {q : Y ⟶ X} {x : X ⟶ A} {U R : Over X}
  {M : NormalizationFamily (q ≫ x) a} {N : NormalizationFamily (q ≫ x) b}

/-- Translations preserving the parameter and lying over specified translations on the cover. -/
structure Lifts (M : NormalizationFamily (q ≫ x) a) (P : Translations U (Over.mk q))
    (F : Translations U (source M)) : Prop where
  invariant {R : Over X} (w : R ⟶ U) (z : R ⟶ source M) :
    (F.act w z).left ≫ M.proj = z.left ≫ M.proj
  equivariant {R : Over X} (w : R ⟶ U) (z : R ⟶ source M) :
    F.act w z ≫ baseMap M = P.act w (z ≫ baseMap M)

variable {P : Translations U (Over.mk q)} {F : Translations U (source M)}
  {G : Translations U (source N)}

lemma Lifts.square (h : Lifts M P F) :
    F.shearHom ≫ U ◁ baseMap M = U ◁ baseMap M ≫ P.shearHom := by
  rw [Translations.shearHom, lift_whiskerLeft, h.equivariant, P.comp_shearHom,
    whiskerLeft_fst, whiskerLeft_snd]

variable [LocallyOfFiniteType (q ≫ x)] [QuasiCompact (q ≫ x)] [IsFinite U.hom] [Etale U.hom]

lemma Lifts.cart (h : Lifts M P F) :
    (product U M P.shear).IsCartesian (product U M (Iso.refl _)) (𝟙 S) F.shearHom.left := by
  have : IsIso F.shearHom.left := inferInstanceAs (IsIso ((Over.forget X).map F.shearHom))
  refine ⟨Category.id_comp _, ?_, ?_⟩
  · rw [product_toFamily, product_toFamily, Iso.refl_hom, Category.comp_id]
    exact congrArg (fun f => Over.Hom.left f) h.square
  · rw [product_proj, product_proj]
    change IsPullback F.shearHom.left ((snd U (source M)).left ≫ M.proj)
      ((snd U (source M)).left ≫ M.proj) (𝟙 S)
    apply IsPullback.of_horiz_isIso
    constructor
    erw [← Category.assoc, ← Over.comp_left, Translations.shearHom, lift_snd, Category.comp_id]
    exact h.invariant _ _

omit [LocallyOfFiniteType (q ≫ x)] [QuasiCompact (q ≫ x)] [IsFinite U.hom] [Etale U.hom] in
private lemma lifts_of_square (f : U ⊗ source M ⟶ U ⊗ source M) [IsIso f]
    (e : f ≫ U ◁ baseMap M = U ◁ baseMap M ≫ P.shearHom)
    (p : f.left ≫ (snd U (source M)).left ≫ M.proj = (snd U (source M)).left ≫ M.proj) :
    ∃ F, Lifts M P F := by
  have h := congrArg (· ≫ fst U (Over.mk q)) e
  simp only [Category.assoc, whiskerLeft_fst, Translations.shearHom, lift_fst] at h
  refine ⟨Translations.ofShear f h, ?_, ?_⟩
  · intro R w z
    have k := congrArg ((lift w z).left ≫ ·) p
    rw [← Category.assoc (lift w z).left (snd U (source M)).left, ← Over.comp_left, lift_snd] at k
    change (lift w z ≫ f ≫ snd U (source M)).left ≫ M.proj = z.left ≫ M.proj
    simpa only [Over.comp_left, Category.assoc] using k
  · intro R w z
    change (lift w z ≫ f ≫ snd _ _) ≫ baseMap M = _
    rw [Category.assoc, Category.assoc, ← whiskerLeft_snd, ← Category.assoc f, e,
      ← Category.assoc, ← Category.assoc, lift_whiskerLeft, P.lift_shearHom, lift_snd]

lemma lifts_of_cart {v : (U ⊗ source M).left ⟶ (U ⊗ source M).left}
    (c : (product U M P.shear).IsCartesian (product U M (Iso.refl _)) (𝟙 S) v) :
    ∃ F, Lifts M P F := by
  have e := c.2.1
  rw [product_toFamily, product_toFamily, Iso.refl_hom, Category.comp_id] at e
  have w : v ≫ (U ⊗ source M).hom = (U ⊗ source M).hom := by
    have t := congrArg (· ≫ (U ⊗ Over.mk q).hom) e
    change (v ≫ (U ◁ baseMap M).left) ≫ (U ⊗ Over.mk q).hom =
      (U ◁ baseMap M ≫ P.shearHom).left ≫ (U ⊗ Over.mk q).hom at t
    rw [Category.assoc, Over.w, Over.w] at t
    exact t
  let f : U ⊗ source M ⟶ U ⊗ source M := Over.homMk v w
  have : IsIso ((Over.forget X).map f) := c.2.2.isIso_fst_of_isIso
  have : IsIso f := isIso_of_reflects_iso f (Over.forget X)
  refine lifts_of_square f (Over.OverMorphism.ext e) ?_
  have p := c.2.2.w
  rw [product_proj, product_proj] at p
  erw [Category.comp_id] at p
  exact p

lemma Lifts.naturality {C : NormalizationFamily (cover U q ≫ x) r} (un : C.IsUniversal)
    (h : Lifts M P F) (g : Lifts N P G) {t : S ⟶ T} {v : M.Z ⟶ N.Z}
    (c : M.IsCartesian N t v) (w : R ⟶ U) (z : R ⟶ source M) :
    F.act w z ≫ sourceMap c = G.act w (z ≫ sourceMap c) := by
  have i := cart_comp h.cart (product_cart U (Iso.refl _) c)
  have j := cart_comp (product_cart U P.shear c) g.cart
  rw [Category.id_comp] at i
  rw [Category.comp_id] at j
  have e : F.shearHom ≫ U ◁ sourceMap c = U ◁ sourceMap c ≫ G.shearHom :=
    Over.OverMorphism.ext (cart_unique un i j)
  have l := congrArg (lift w z ≫ ·) e
  rw [← Category.assoc, ← Category.assoc, F.lift_shearHom, lift_whiskerLeft,
    lift_whiskerLeft, G.lift_shearHom] at l
  simpa only [lift_snd] using congrArg (· ≫ snd U (source N)) l

lemma Lifts.unique {C : NormalizationFamily (cover U q ≫ x) r} (un : C.IsUniversal)
    {F' : Translations U (source M)} (h : Lifts M P F) (g : Lifts M P F')
    (w : R ⟶ U) (z : R ⟶ source M) : F.act w z = F'.act w z := by
  have e : F.shearHom = F'.shearHom := Over.OverMorphism.ext (cart_unique un h.cart g.cart)
  have l := congrArg (lift w z ≫ ·) e
  rw [F.lift_shearHom, F'.lift_shearHom] at l
  simpa only [lift_snd] using congrArg (· ≫ snd U (source M)) l

variable {W : GroupScheme X} {ρ : SchemeAction W (Over.mk q)}
  {H : Translations W.X (source M)}

omit [LocallyOfFiniteType (q ≫ x)] [QuasiCompact (q ≫ x)] in
lemma action_lifts (L : RelativeEquivariantNormalization x ρ a) :
    Lifts L.family (Translations.ofAction ρ) (Translations.ofAction L.action) :=
  ⟨fun w z => L.invariant _ w z, fun w z => Over.OverMorphism.ext (L.equivariant _ w z)⟩

variable [IsFinite (W.X ⊗ W.X).hom] [Etale (W.X ⊗ W.X).hom]
    {C : NormalizationFamily (cover (W.X ⊗ W.X) q ≫ x) r}

/-- Compare the two lifts over pairs of group elements, using universality for the
product cover parametrized by those pairs. -/
lemma Lifts.mul (h : Lifts M (Translations.ofAction ρ) H) (un : C.IsUniversal)
    (w w' : R ⟶ W.X) (z : R ⟶ source M) : H.act (w * w') z = H.act w (H.act w' z) := by
  let l := fst W.X W.X
  let k := snd W.X W.X
  let P := (Translations.ofAction ρ).restrict (l * k)
  have i : Lifts M P (H.restrict (l * k)) :=
    ⟨fun u z => h.invariant (u ≫ (l * k)) z, fun u z => h.equivariant (u ≫ (l * k)) z⟩
  have j : Lifts M P ((H.restrict l).after (H.restrict k)) := by
    constructor
    · intro T u z
      exact (h.invariant (u ≫ l) _).trans (h.invariant (u ≫ k) z)
    · intro T u z
      change H.act (u ≫ l) (H.act (u ≫ k) z) ≫ baseMap M =
        ρ.act (u ≫ (l * k)) (z ≫ baseMap M)
      rw [h.equivariant, h.equivariant, MonObj.comp_mul, ρ.act_mul]
      rfl
  have e := Lifts.unique un i j (lift w w') z
  change H.act (lift w w' ≫ (l * k)) z = H.act (lift w w' ≫ l) (H.act (lift w w' ≫ k) z) at e
  simpa only [MonObj.comp_mul, l, k, lift_fst, lift_snd] using e

/-- Turn a lift of the translations into an equivariant normalization. -/
def Lifts.equivariantFamily (h : Lifts M (Translations.ofAction ρ) H) (un : C.IsUniversal) :
    RelativeEquivariantNormalization x ρ a where
  family := M
  action := H.action (h.mul un)
  invariant R w z := by rw [Translations.action_act]; exact h.invariant _ _
  equivariant R w z := by
    rw [Translations.action_act]
    exact congrArg (fun f => Over.Hom.left f) (h.equivariant w z)

end Langlands.AlgebraicGeometry.RelativeLift
