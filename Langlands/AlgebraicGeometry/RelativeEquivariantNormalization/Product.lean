import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Etale
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.FiniteType

/-! # Products of normalizations over the base curve -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry

universe u

noncomputable section
namespace Langlands.AlgebraicGeometry.RelativeLift

variable {A Y X S T D : Scheme.{u}} {a : S ⟶ A} {b : T ⟶ A} {r : D ⟶ A}

section Cartesian
variable {y : Y ⟶ A} {M : NormalizationFamily y a} {N : NormalizationFamily y b}
  {C : NormalizationFamily y r} {t : S ⟶ T} {c : T ⟶ D}
  {v : M.Z ⟶ N.Z} {f : N.Z ⟶ C.Z}

lemma cart_comp (h : M.IsCartesian N t v) (g : N.IsCartesian C c f) :
    M.IsCartesian C (t ≫ c) (v ≫ f) :=
  ⟨by rw [Category.assoc, g.1, h.1], by rw [Category.assoc, g.2.1, h.2.1],
    h.2.2.paste_horiz g.2.2⟩

lemma cart_unique (un : C.IsUniversal) {v' : M.Z ⟶ N.Z}
    (h : M.IsCartesian N t v) (h' : M.IsCartesian N t v') : v = v' := by
  obtain ⟨⟨c, f⟩, g, _⟩ := un.2 _ _ N
  have e := (un.2 _ _ M).unique (y₁ := (t ≫ c, v ≫ f)) (y₂ := (t ≫ c, v' ≫ f))
    (cart_comp h g) (cart_comp h' g)
  exact g.2.2.hom_ext (congrArg Prod.snd e) (h.2.2.w.trans h'.2.2.w.symm)

lemma cart_compare {M' : NormalizationFamily y a} {d : S ⟶ D}
    {u : M.Z ⟶ C.Z} {w : M'.Z ⟶ C.Z}
    (h : M.IsCartesian C d u) (g : M'.IsCartesian C d w) :
    ∃ i, M.IsCartesian M' (𝟙 S) i := by
  have hu := h.2.2
  rw [← Category.id_comp d] at hu
  have sq := hu.of_right' g.2.2
  refine ⟨_, Category.id_comp _, ?_, sq⟩
  simp only [← g.2.1, ← Category.assoc, IsPullback.lift_fst, h.2.1]

end Cartesian

variable {q : Y ⟶ X} {x : X ⟶ A} (U : Over X)

abbrev source (M : NormalizationFamily (q ≫ x) a) : Over X := Over.mk (M.toFamily ≫ q)

abbrev baseMap (M : NormalizationFamily (q ≫ x) a) : source M ⟶ Over.mk q :=
  Over.homMk M.toFamily rfl

abbrev cover (q : Y ⟶ X) := (snd U (Over.mk q)).left ≫ q

lemma whisker_square {Z V : Over X} (f : Z ⟶ V) :
    IsPullback (U ◁ f).left (snd U Z).left (snd U V).left f.left := by
  refine IsPullback.of_right ?_ (Over.whiskerLeft_left_snd (R := U) f)
    (IsPullback.of_hasPullback U.hom V.hom)
  rw [Over.whiskerLeft_left_fst, Over.w]
  exact IsPullback.of_hasPullback U.hom Z.hom

lemma cover_property [IsFinite U.hom] [Etale U.hom] [Surjective U.hom]
    (h : IsGenericallyEtaleCurveCover q x) : IsGenericallyEtaleCurveCover (cover U q) x := by
  rw [cover, Over.snd_left]
  exact h.of_finite_etale _

variable (M : NormalizationFamily (q ≫ x) a) (σ : U ⊗ Over.mk q ≅ U ⊗ Over.mk q)

private lemma product_square :
    IsPullback ((U ◁ baseMap M) ≫ σ.hom).left (snd U (source M)).left
      (σ.inv.left ≫ (snd U (Over.mk q)).left) M.toFamily := by
  have : IsIso σ.inv.left := inferInstanceAs (IsIso ((Over.forget X).map σ.inv))
  have sq : IsPullback ((U ◁ baseMap M) ≫ σ.hom).left (𝟙 _) σ.inv.left
      (U ◁ baseMap M).left := by
    apply IsPullback.of_vert_isIso
    constructor
    rw [← Over.comp_left, Category.assoc, σ.hom_inv_id, Category.comp_id, Category.id_comp]
  have p := sq.paste_vert (whisker_square U (baseMap M))
  rw [Category.id_comp] at p
  exact p

private lemma product_eq :
    (σ.inv.left ≫ (snd U (Over.mk q)).left) ≫ q ≫ x = cover U q ≫ x := by
  have h : (snd U (Over.mk q)).left ≫ q = (U ⊗ Over.mk q).hom := Over.w _
  rw [← Category.assoc _ q, Category.assoc _ _ q, h, Over.w, cover, h]

variable [LocallyOfFiniteType (q ≫ x)] [QuasiCompact (q ≫ x)] [IsFinite U.hom] [Etale U.hom]

/-- Product with a finite étale scheme over the curve, followed on the target by `σ`. -/
def product : NormalizationFamily (cover U q ≫ x) a := by
  have : IsIso σ.inv.left := inferInstanceAs (IsIso ((Over.forget X).map σ.inv))
  have : IsFinite (snd U (Over.mk q)).left := by rw [Over.snd_left]; infer_instance
  have : Etale (snd U (Over.mk q)).left := by rw [Over.snd_left]; infer_instance
  exact M.etaleLift (product_eq U σ) (product_square U M σ)

@[simp] lemma product_toFamily : (product U M σ).toFamily = ((U ◁ baseMap M) ≫ σ.hom).left :=
  by unfold product; rw [NormalizationFamily.etaleLift_toFamily]

@[simp] lemma product_proj : (product U M σ).proj = (snd U (source M)).left ≫ M.proj :=
  by unfold product; rw [NormalizationFamily.etaleLift_proj]

variable {M} {N : NormalizationFamily (q ≫ x) b} {t : S ⟶ T} {v : M.Z ⟶ N.Z}

abbrev sourceMap (h : M.IsCartesian N t v) : source M ⟶ source N :=
  Over.homMk v (by change v ≫ N.toFamily ≫ q = M.toFamily ≫ q; rw [← Category.assoc, h.2.1])

lemma product_cart (h : M.IsCartesian N t v) :
    (product U M σ).IsCartesian (product U N σ) t (U ◁ sourceMap h).left := by
  have e : sourceMap h ≫ baseMap N = baseMap M := Over.OverMorphism.ext h.2.1
  refine ⟨h.1, ?_, ?_⟩
  · rw [product_toFamily, product_toFamily]
    erw [← Over.comp_left, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, e]
  · rw [product_proj, product_proj]
    exact (whisker_square U (sourceMap h)).paste_vert h.2.2

end Langlands.AlgebraicGeometry.RelativeLift
