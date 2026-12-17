import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Comparison
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.LiftStatement

/-! # Detecting lifts by two ordinary classifying maps -/

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme (SchemeAction)

universe u

namespace Langlands.AlgebraicGeometry
namespace RelativeLift

variable {A Y X S T D : Scheme.{u}} {a : S ⟶ A} {b : T ⟶ A} {r : D ⟶ A}
  {q : Y ⟶ X} {x : X ⟶ A} {W : GroupScheme X} {ρ : SchemeAction W (Over.mk q)}

private lemma group_surjective (W : GroupScheme X) : Surjective W.X.hom := by
  let e : Over.mk (𝟙 X) ⟶ W.X := 1
  have : Surjective (e.left ≫ W.X.hom) := by
    rw [Over.w]
    exact inferInstanceAs (Surjective (𝟙 X))
  exact Surjective.of_comp e.left W.X.hom

variable [LocallyOfFiniteType (q ≫ x)] [QuasiCompact (q ≫ x)] [IsFinite W.X.hom] [Etale W.X.hom]
  {C : NormalizationFamily (cover W.X q ≫ x) r}

private lemma equivariant_cart (un : C.IsUniversal)
    (L : RelativeEquivariantNormalization x ρ a) (L' : RelativeEquivariantNormalization x ρ b)
    (t : S ⟶ T) (v : L.family.Z ⟶ L'.family.Z)
    (h : L.family.IsCartesian L'.family t v) : L.IsCartesian L' t v := by
  refine ⟨h, ?_⟩
  intro R w z z' e
  have ez : z ≫ sourceMap h = z' := Over.OverMorphism.ext e
  subst z'
  exact congrArg (fun f => Over.Hom.left f)
    (Lifts.naturality un (action_lifts L) (action_lifts L') h w z)

variable [IsFinite (W.X ⊗ W.X).hom] [Etale (W.X ⊗ W.X).hom]
  {D₂ : Scheme.{u}} {r₂ : D₂ ⟶ A}
  {C₂ : NormalizationFamily (cover (W.X ⊗ W.X) q ≫ x) r₂}

private lemma lift_iff (un : C.IsUniversal) (un₂ : C₂.IsUniversal)
    (ρ : SchemeAction W (Over.mk q)) (M : NormalizationFamily (q ≫ x) a)
    {c d : S ⟶ D} {f : (product W.X M (Translations.ofAction ρ).shear).Z ⟶ C.Z}
    {g : (product W.X M (Iso.refl _)).Z ⟶ C.Z}
    (h : (product W.X M (Translations.ofAction ρ).shear).IsCartesian C c f)
    (k : (product W.X M (Iso.refl _)).IsCartesian C d g) :
    c = d ↔ ∃ L : RelativeEquivariantNormalization x ρ a, L.family = M := by
  constructor
  · rintro rfl
    obtain ⟨i, hi⟩ := cart_compare h k
    obtain ⟨F, hf⟩ := lifts_of_cart hi
    exact ⟨hf.equivariantFamily un₂, rfl⟩
  · rintro ⟨L, rfl⟩
    have j := cart_comp (action_lifts L).cart k
    rw [Category.id_comp] at j
    exact congrArg Prod.fst ((un.2 _ _ _).unique (y₁ := (c, f)) (y₂ := (d, _)) h j)

end RelativeLift

open RelativeLift

/-- Compare the ordinary and action-twisted products with the relative group.
Their classifying maps agree exactly where the action lifts. -/
theorem relativeActionLift : RelativeActionLiftStatement.{u} := by
  intro ordinary Y X A q x hA W hW eW ρ h B p N _
  have : Surjective W.X.hom := group_surjective W
  have : IsFinite (W.X ⊗ W.X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : Etale (W.X ⊗ W.X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : Surjective (W.X ⊗ W.X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : IsFinite q := h.2.2.2.1
  have : Smooth x := h.2.1
  have : QuasiCompact x := h.1.quasiCompact
  have H := cover_property W.X h
  obtain ⟨D, r, C, sep, ft, qc, un⟩ := ordinary _ _ _ _ _ H
  obtain ⟨D₂, r₂, C₂, _, _, _, un₂⟩ := ordinary _ _ _ _ _ (cover_property (W.X ⊗ W.X) h)
  obtain ⟨⟨c, f⟩, hc, _⟩ := un.2 _ _ (product W.X N (Translations.ofAction ρ).shear)
  obtain ⟨⟨d, g⟩, hd, _⟩ := un.2 _ _ (product W.X N (Iso.refl _))
  refine ⟨_, cover W.X q, D, r, C, c, d, H, un, sep, ft, qc, hc.1, hd.1, ?_, ?_⟩
  · intro S a M t v hM
    exact lift_iff un un₂ ρ M (cart_comp (product_cart W.X _ hM) hc)
      (cart_comp (product_cart W.X _ hM) hd)
  · intro S T a b L L' t v hv
    exact equivariant_cart un L L' t v hv

end Langlands.AlgebraicGeometry
