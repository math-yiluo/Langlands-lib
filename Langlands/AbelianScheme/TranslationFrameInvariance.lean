import Langlands.AlgebraicGeometry.GlobalFrameInvariance
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon

/-! # Global frames of relative differentials of a monoid scheme are translation invariant -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Scheme

open Langlands.Scheme.Modules

variable {S : AlgebraicGeometry.Scheme.{u}} (G : Over S) [MonObj G]

/-- The multiplication of a monoid object over `S`, as a morphism of schemes on the fibre
product `G ×_S G`. -/
def monoidMul : Limits.pullback G.hom G.hom ⟶ G.left := μ[G].left

/-- The unit section of a monoid object over `S`. -/
def monoidOne : S ⟶ G.left := η[G].left

lemma monoidOne_w : monoidOne G ≫ G.hom = 𝟙 S := Over.w η[G]

/-- The family of left translations `(x, b) ↦ b · x` of a monoid object over `S`, parametrized
by the second factor of `G ×_S G`. -/
def leftTranslationFamily : Limits.pullback G.hom G.hom ⟶ G.left :=
  (lift (snd G G) (fst G G) ≫ μ[G]).left

lemma leftTranslationFamily_w :
    leftTranslationFamily G ≫ G.hom = Limits.pullback.snd G.hom G.hom ≫ G.hom := by
  rw [← Limits.pullback.condition]
  exact Over.w (lift (snd G G) (fst G G) ≫ μ[G])

/-- The left translation family is the identity over the unit section. -/
lemma unitFibreInclusion_leftTranslationFamily :
    unitFibreInclusion G.hom (monoidOne G) (monoidOne_w G) ≫ leftTranslationFamily G =
      𝟙 G.left := by
  have key : unitFibreInclusion G.hom (monoidOne G) (monoidOne_w G) =
      (lift (𝟙 G) (toUnit G ≫ η[G])).left := rfl
  rw [key, leftTranslationFamily, ← Over.comp_left, ← Category.assoc, comp_lift, lift_snd,
    lift_fst, MonObj.lift_comp_one_left]
  rfl

variable [Smooth G.hom] [IsProper G.hom] [GeometricallyConnected G.hom]
variable {κ : Type u} [Fintype κ]

/-- Left translation by a family of points `s` of `G` parametrized by `T` fixes every global
frame of `Ω_{G/S}`: transporting a frame member along `x ↦ s · x` is transporting it
along `x`. -/
theorem formTransport_globalSectionBasis_mul
    (E : SheafOfModules.free (R := G.left.ringCatSheaf) κ ≅ relativeDifferentials G.hom)
    {X T : AlgebraicGeometry.Scheme.{u}} (fX : X ⟶ T) (tS : T ⟶ S) (s : T ⟶ G.left)
    (hs : s ≫ G.hom = tS) (x : X ⟶ G.left) (hx : x ≫ G.hom = fX ≫ tS)
    (hl : (fX ≫ s) ≫ G.hom = x ≫ G.hom)
    (w : (Limits.pullback.lift (fX ≫ s) x hl ≫ monoidMul G) ≫ G.hom = fX ≫ tS)
    {V : X.Opens} (h : V ≤ (Limits.pullback.lift (fX ≫ s) x hl ≫ monoidMul G) ⁻¹ᵁ ⊤)
    (h' : V ≤ x ⁻¹ᵁ ⊤) (i : κ) :
    formTransport (Limits.pullback.lift (fX ≫ s) x hl ≫ monoidMul G) tS w h
        (globalSectionBasis E ⊤ i) =
      formTransport x tS hx h' (globalSectionBasis E ⊤ i) := by
  let L := Limits.pullback.lift x (fX ≫ s) hl.symm
  have hL : L ≫ Limits.pullback.snd G.hom G.hom = fX ≫ s := Limits.pullback.lift_snd _ _ _
  have hfst : L ≫ Limits.pullback.fst G.hom G.hom = x := Limits.pullback.lift_fst _ _ _
  have heq :
      Limits.pullback.lift (fX ≫ s) x hl ≫ monoidMul G = L ≫ leftTranslationFamily G := by
    rw [leftTranslationFamily, Over.comp_left, ← Category.assoc]
    congr 1
    apply Limits.pullback.hom_ext
    · rw [Limits.pullback.lift_fst, Category.assoc]
      change _ = L ≫ Limits.pullback.lift (Limits.pullback.snd G.hom G.hom)
        (Limits.pullback.fst G.hom G.hom) Limits.pullback.condition.symm ≫
          Limits.pullback.fst G.hom G.hom
      rw [Limits.pullback.lift_fst, hL]
    · rw [Limits.pullback.lift_snd, Category.assoc]
      change _ = L ≫ Limits.pullback.lift (Limits.pullback.snd G.hom G.hom)
        (Limits.pullback.fst G.hom G.hom) Limits.pullback.condition.symm ≫
          Limits.pullback.snd G.hom G.hom
      rw [Limits.pullback.lift_snd, hfst]
  have w₁ : (L ≫ leftTranslationFamily G) ≫ G.hom = fX ≫ tS := by rw [← heq]; exact w
  rw [formTransport_congr heq rfl w w₁ h (fun _ _ => trivial),
    formTransport_globalSectionBasis_translate G.hom (monoidOne G) (monoidOne_w G) E
      (leftTranslationFamily G) (leftTranslationFamily_w G)
      (unitFibreInclusion_leftTranslationFamily G) fX tS s hs L hL w₁
      (by rw [hfst]; exact hx) (fun _ _ => trivial) (fun _ _ => trivial) i]
  exact formTransport_congr hfst rfl _ _ _ _ _

end Langlands.Scheme
