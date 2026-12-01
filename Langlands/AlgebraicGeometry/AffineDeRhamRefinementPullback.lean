import Langlands.AlgebraicGeometry.AffineCechDeRhamChernPullback
import Langlands.AlgebraicGeometry.AffineDeRhamRefinementH2

/-! # Functoriality of the degree-two pullback and refinement -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

section Composition

variable {R : Type u} [CommRing R] {X Y Z : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {h : Z ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  {W : Scheme.AffineOpenCover.{u} Z}
  (a : X ⟶ Y) (ha : a ≫ g = f) (α : U.I₀ → V.I₀)
  (hα : ∀ j, coverOpens U j ≤ a ⁻¹ᵁ coverOpens V (α j))
  (b : Y ⟶ Z) (hb : b ≫ h = g) (β : V.I₀ → W.I₀)
  (hβ : ∀ j, coverOpens V j ≤ b ⁻¹ᵁ coverOpens W (β j))
  [Smooth f] [Smooth g] [Smooth h] [IsSeparated f] [IsSeparated g] [IsSeparated h]
  [Finite U.I₀] [Finite V.I₀] [Finite W.I₀]

omit [Smooth f] [Smooth g] [Smooth h] [IsSeparated f] [IsSeparated g] [IsSeparated h]
  [Finite U.I₀] [Finite V.I₀] [Finite W.I₀] in
include hα hβ in
private lemma composite_chart' (j : U.I₀) :
    coverOpens U j ≤ (a ≫ b) ⁻¹ᵁ coverOpens W ((β ∘ α) j) :=
  (hα j).trans (a.preimage_mono (hβ (α j)))

/-- The degree-two pullback is contravariantly functorial for composites with
the composite chart assignment. -/
theorem exteriorCechH2Pullback_comp (x : H2 h W) :
    exteriorCechH2Pullback a ha α hα (exteriorCechH2Pullback b hb β hβ x) =
      exteriorCechH2Pullback (a ≫ b) (by rw [Category.assoc, hb, ha]) (β ∘ α)
        (composite_chart' a α hα b β hβ) x := by
  have hT : exteriorCechTotalPullback b hb β hβ ≫ exteriorCechTotalPullback a ha α hα =
      exteriorCechTotalPullback (a ≫ b) (by rw [Category.assoc, hb, ha]) (β ∘ α)
        (composite_chart' a α hα b β hβ) := by
    change (HomologicalComplex₂.totalFunctor _ _ _ up).map (exteriorCechBicomplexPullback b hb β hβ) ≫
      (HomologicalComplex₂.totalFunctor _ _ _ up).map (exteriorCechBicomplexPullback a ha α hα) = _
    rw [← Functor.map_comp, exteriorCechBicomplexPullback_comp]
    rfl
  change ((exteriorCechTotalH2Iso g V).inv ≫ homologyMap (exteriorCechTotalPullback a ha α hα) 2 ≫
      (exteriorCechTotalH2Iso f U).hom)
      (((exteriorCechTotalH2Iso h W).inv ≫ homologyMap (exteriorCechTotalPullback b hb β hβ) 2 ≫
        (exteriorCechTotalH2Iso g V).hom) x) =
    ((exteriorCechTotalH2Iso h W).inv ≫ homologyMap (exteriorCechTotalPullback (a ≫ b)
      (by rw [Category.assoc, hb, ha]) (β ∘ α) (composite_chart' a α hα b β hβ)) 2 ≫
      (exteriorCechTotalH2Iso f U).hom) x
  simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  rw [← hT, homologyMap_comp, ConcreteCategory.comp_apply]

end Composition

section Congr

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  [Smooth f] [Smooth g] [IsSeparated f] [IsSeparated g] [Finite U.I₀] [Finite V.I₀]

/-- The degree-two pullback depends only on the morphism and the chart
assignment. -/
lemma exteriorCechH2Pullback_congr {a a' : X ⟶ Y} (ha : a ≫ g = f) (ha' : a' ≫ g = f)
    {α α' : U.I₀ → V.I₀} (hα : ∀ j, coverOpens U j ≤ a ⁻¹ᵁ coverOpens V (α j))
    (hα' : ∀ j, coverOpens U j ≤ a' ⁻¹ᵁ coverOpens V (α' j)) (e : a = a') (eα : α = α')
    (x : H2 g V) :
    exteriorCechH2Pullback a ha α hα x = exteriorCechH2Pullback a' ha' α' hα' x := by
  subst e eα
  rfl

end Congr

section Refinement

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R))
  (U V : Scheme.AffineOpenCover.{u} X)
  (β : V.I₀ → U.I₀) (hβ : ∀ i, coverOpens V i ≤ coverOpens U (β i))
  [Smooth f] [IsSeparated f] [Finite U.I₀] [Finite V.I₀]

/-- Refinement of explicit degree-two classes is the pullback along the
identity morphism with the refinement chart assignment. -/
theorem refinementH2_eq_pullback (x : H2 f U) :
    refinementH2 f U V β hβ x = exteriorCechH2Pullback (𝟙 X) (Category.id_comp f) β hβ x := by
  obtain ⟨z, rfl⟩ := (boundariesTwo f U).mkQ_surjective x
  rw [refinementH2_class, exteriorCechH2Pullback_mkQ_eq]
  congr 1

omit [Finite U.I₀] [Finite V.I₀] in
include hβ in
private lemma refine_chart (i : V.I₀) : coverOpens V i ≤ (𝟙 X) ⁻¹ᵁ coverOpens U (β i) := hβ i

/-- Refinement commutes with the pullback along an endomorphism over the base
whose chart assignments on the two covers are compatible with the refinement. -/
theorem refinementH2_exteriorCechH2Pullback (σ : X ⟶ X) (hσ : σ ≫ f = f)
    (τ : U.I₀ → U.I₀) (hτ : ∀ j, coverOpens U j ≤ σ ⁻¹ᵁ coverOpens U (τ j))
    (τ' : V.I₀ → V.I₀) (hτ' : ∀ j, coverOpens V j ≤ σ ⁻¹ᵁ coverOpens V (τ' j))
    (hcomm : β ∘ τ' = τ ∘ β) (x : H2 f U) :
    refinementH2 f U V β hβ (exteriorCechH2Pullback σ hσ τ hτ x) =
      exteriorCechH2Pullback σ hσ τ' hτ' (refinementH2 f U V β hβ x) := by
  rw [refinementH2_eq_pullback, refinementH2_eq_pullback,
    exteriorCechH2Pullback_comp (𝟙 X) (Category.id_comp f) β (refine_chart U V β hβ) σ hσ τ hτ,
    exteriorCechH2Pullback_comp σ hσ τ' hτ' (𝟙 X) (Category.id_comp f) β (refine_chart U V β hβ)]
  exact exteriorCechH2Pullback_congr _ _ _ _ (by simp) hcomm.symm x

end Refinement

end Langlands.AlgebraicGeometry.AffineCechDeRham
