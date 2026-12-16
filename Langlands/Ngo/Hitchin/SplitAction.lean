import Langlands.GroupScheme.SchemeAction
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.CategoryTheory.Endomorphism

/-! # The semidirect product action over a splitting cover

Ngô, §§4.10 and 5.4.2. The outer group acts on the splitting cover,
while a Weyl element acts in the resulting frame on the cameral curve.
-/

noncomputable section
universe u v w

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

variable {S : Scheme.{u}} {W : Type v} [Group W] {D : Type w} [Group D]

/-- Sections of the acting group over a cover, compatible with the deck
transformations and the prescribed action of `D` on `W`. For a right torsor,
`deck d` acts on a frame by right multiplication by `d⁻¹`. -/
structure DeckSections (P : Over S) (H : GroupScheme S) (φ : D →* MulAut W) where
  deck : D →* Aut P
  coord : W →* (P ⟶ H.X)
  change : ∀ (d : D) (w : W), (deck d).asIso.hom ≫ coord (φ d w) = coord w

namespace DeckSections

variable {H : GroupScheme S} {P Y Y' R : Over S} {φ : D →* MulAut W}
  (F : DeckSections P H φ) (a : SchemeAction H Y)

/-- Pull back the sections and the deck action together, for example
from the curve to the curve times a parameter scheme. -/
def pullback {S' : Scheme.{u}} (f : S' ⟶ S) :
    DeckSections ((Over.pullback f).obj P) ((GroupScheme.baseChange f).obj H) φ where
  deck := ((Over.pullback f).mapAut P).comp F.deck
  coord := (Over.pullback f).homMonoidHom.comp F.coord
  change d w := by
    change (Over.pullback f).map (F.deck d).asIso.hom ≫
      (Over.pullback f).map (F.coord (φ d w)) = (Over.pullback f).map (F.coord w)
    rw [← Functor.map_comp, F.change]

/-- Act on the two factors, using the new frame for the first coordinate. -/
def transform (g : SemidirectProduct W D φ) : Y ⊗ P ⟶ Y ⊗ P :=
  lift (a.act (snd Y P ≫ (F.deck g.right).asIso.hom ≫ F.coord g.left) (fst Y P))
    (snd Y P ≫ (F.deck g.right).asIso.hom)

@[reassoc (attr := simp)]
theorem transform_snd (g : SemidirectProduct W D φ) :
    F.transform a g ≫ snd Y P = snd Y P ≫ (F.deck g.right).asIso.hom :=
  lift_snd _ _

@[reassoc (attr := simp)]
theorem transform_fst (g : SemidirectProduct W D φ) :
    F.transform a g ≫ fst Y P =
      a.act (snd Y P ≫ (F.deck g.right).asIso.hom ≫ F.coord g.left) (fst Y P) :=
  lift_fst _ _

theorem transform_one : F.transform a 1 = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [Aut.one_asIso, MonObj.comp_one]

theorem transform_mul (g h : SemidirectProduct W D φ) :
    F.transform a (g * h) = F.transform a h ≫ F.transform a g := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [transform_fst, Category.assoc, transform_fst, a.naturality,
      transform_fst, transform_snd_assoc, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, map_mul, Aut.mul_asIso, Iso.trans_hom, map_mul]
    simp only [Category.assoc, MonObj.comp_mul, F.change, a.act_mul]
  · simp [Aut.mul_asIso]

/-- The action of the semidirect product on the fibre product in the slice. -/
def action : SemidirectProduct W D φ →* Aut (Y ⊗ P) where
  toFun g := Aut.of
    { hom := F.transform a g
      inv := F.transform a g⁻¹
      hom_inv_id := by rw [← transform_mul, inv_mul_cancel, transform_one]
      inv_hom_id := by rw [← transform_mul, mul_inv_cancel, transform_one] }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    exact F.transform_one a
  map_mul' g h := by
    apply Aut.ext
    apply Iso.ext
    exact F.transform_mul a g h

theorem action_hom (g : SemidirectProduct W D φ) :
    (F.action a g).asIso.hom = F.transform a g := rfl

/-- Formula on an arbitrary test scheme over the base. -/
theorem lift_action (g : SemidirectProduct W D φ) (y : R ⟶ Y) (p : R ⟶ P) :
    lift y p ≫ (F.action a g).asIso.hom =
      lift (a.act (p ≫ (F.deck g.right).asIso.hom ≫ F.coord g.left) y)
        (p ≫ (F.deck g.right).asIso.hom) := by
  rw [action_hom, transform, comp_lift, a.naturality]
  simp

/-- Equivariance for the original group scheme implies equivariance on
products with the splitting cover. -/
theorem action_naturality (a' : SchemeAction H Y') (f : Y ⟶ Y')
    (hf : ∀ (R : Over S) (h : R ⟶ H.X) (y : R ⟶ Y), a.act h y ≫ f = a'.act h (y ≫ f))
    (g : SemidirectProduct W D φ) :
    (F.action a g).asIso.hom ≫ (f ⊗ₘ 𝟙 P) = (f ⊗ₘ 𝟙 P) ≫ (F.action a' g).asIso.hom := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [action_hom, hf, a'.naturality]
  · simp [action_hom]

theorem action_eq_iff (g : SemidirectProduct W D φ) (z z' : R ⟶ Y ⊗ P) :
    z' = z ≫ (F.action a g).asIso.hom ↔
      z' ≫ snd Y P = z ≫ snd Y P ≫ (F.deck g.right).asIso.hom ∧
      z' ≫ fst Y P = a.act (z' ≫ snd Y P ≫ F.coord g.left) (z ≫ fst Y P) := by
  constructor
  · rintro rfl
    simp [action_hom, a.naturality]
  · rintro ⟨hp, hy⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [hy, ← Category.assoc z', hp]
      simp [action_hom, a.naturality]
    · simpa [action_hom] using hp

/-- Simple transitivity on a test fibre where the deck transformations and
the group scheme act simply transitively and every frame identifies `W`
with the points of the group scheme. -/
theorem action_simplyTransitive
    (hp : ∀ p p' : R ⟶ P, ∃! d : D, p' = p ≫ (F.deck d).asIso.hom)
    (hc : ∀ p : R ⟶ P, Function.Bijective (fun w => p ≫ F.coord w))
    (hy : ∀ y y' : R ⟶ Y, ∃! h : R ⟶ H.X, y' = a.act h y)
    (z z' : R ⟶ Y ⊗ P) :
    ∃! g : SemidirectProduct W D φ, z' = z ≫ (F.action a g).asIso.hom := by
  obtain ⟨d, hd, ud⟩ := hp (z ≫ snd Y P) (z' ≫ snd Y P)
  obtain ⟨h, hh, uh⟩ := hy (z ≫ fst Y P) (z' ≫ fst Y P)
  obtain ⟨w, rfl⟩ := (hc (z' ≫ snd Y P)).surjective h
  refine ⟨⟨w, d⟩, (F.action_eq_iff a _ z z').mpr ?_, ?_⟩
  · exact ⟨by simpa using hd, by simpa using hh⟩
  · intro g hg
    obtain ⟨h₁, h₂⟩ := (F.action_eq_iff a g z z').mp hg
    apply SemidirectProduct.ext
    · apply (hc (z' ≫ snd Y P)).injective
      apply uh
      simpa using h₂
    · apply ud
      simpa using h₁

/-- A fixed point forces trivial outer part whenever the deck action is free. -/
theorem right_eq_one_of_fixed
    (hp : ∀ (p : R ⟶ P) (d : D), p = p ≫ (F.deck d).asIso.hom → d = 1)
    (g : SemidirectProduct W D φ) (z : R ⟶ Y ⊗ P)
    (hz : z = z ≫ (F.action a g).asIso.hom) : g.right = 1 := by
  apply hp (z ≫ snd Y P)
  simpa using ((F.action_eq_iff a g z z).mp hz).1

end DeckSections

end Langlands.Ngo.Hitchin
