import Langlands.Cohomology.ArtinComparison.HigherDirectImageStalk
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Effacement in the middle of an exact sequence -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Over (Spec (.of ℂ))) (R : Type) [CommRing R]

/-- Local effacement transfers along an isomorphism of presheaves. -/
theorem EffacedAtComplexPoints.of_iso {P Q : X.left.Etaleᵒᵖ ⥤ ModuleCat.{0} R}
    (h : EffacedAtComplexPoints X R P) (e : P ≅ Q) : EffacedAtComplexPoints X R Q := by
  intro x U u a
  obtain ⟨V, f, v, hv, ha⟩ := h x U u (e.inv.app (op U) a)
  refine ⟨V, f, v, hv, ?_⟩
  apply (ModuleCat.mono_iff_injective (e.inv.app (op V))).mp inferInstance
  rw [map_zero]
  exact (ConcreteCategory.congr_hom (e.inv.naturality f.op) a).trans ha

/-- If the two outer presheaves of a pointwise exact sequence are effaced
on pointed étale refinements, the middle presheaf is also effaced. -/
theorem effacedAtComplexPoints_of_pointwise_exact
    (S : ShortComplex (X.left.Etaleᵒᵖ ⥤ ModuleCat.{0} R))
    (hS : ∀ U, (S.map ((evaluation X.left.Etaleᵒᵖ (ModuleCat.{0} R)).obj (op U))).Exact)
    (h₁ : EffacedAtComplexPoints X R S.X₁) (h₃ : EffacedAtComplexPoints X R S.X₃) :
    EffacedAtComplexPoints X R S.X₂ := by
  intro x U u a
  let p := complexEtalePoint X x
  obtain ⟨V, f, v, hv, ha⟩ := h₃ x U u (S.g.app (op U) a)
  have hga : S.g.app (op V) (S.X₂.map f.op a) = 0 := by
    change (S.X₂.map f.op ≫ S.g.app (op V)) a = 0
    rw [S.g.naturality, ModuleCat.comp_apply]
    exact ha
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hS V) (S.X₂.map f.op a) hga
  change S.f.app (op V) b = S.X₂.map f.op a at hb
  obtain ⟨W, g, w, hw, hbw⟩ := h₁ x V v b
  refine ⟨W, g ≫ f, w, ?_, ?_⟩
  · change p.fiber.map (g ≫ f) w = u
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hw, hv]
  · rw [op_comp, Functor.map_comp, ModuleCat.comp_apply, ← hb, ← ModuleCat.comp_apply,
      ← S.f.naturality, ModuleCat.comp_apply, hbw, map_zero]

end Langlands.Cohomology.ArtinComparison
