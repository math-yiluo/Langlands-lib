import Langlands.GroupScheme.Descent.SchemeSolution
import Langlands.GroupScheme.Descent.DvrSmoothEffectivityStatement
import Langlands.GroupScheme.Descent.DvrSmoothStableQuasiAffineCoverStatement
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # Stable affine opens from a solution of a descent datum -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

namespace Langlands.GroupScheme.Descent

variable {B S : Scheme.{u}}

namespace Solution

variable {p : S ⟶ B} {G : GroupScheme S} {D : Datum p G}

/-- The inverse image of every open of the descended group is stable under the datum. -/
theorem preimage_source_eq (s : Solution D) (V : s.obj.X.left.Opens) :
    D.source ⁻¹ᵁ (s.schemeProj ⁻¹ᵁ V) = D.target ⁻¹ᵁ (s.schemeProj ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, s.schemeProj_relation]

instance isIso_iso_inv (s : Solution D) : IsIso s.iso.inv.hom.hom.left :=
  inferInstanceAs (IsIso (((Grp.forget (Over S)) ⋙ Over.forget S).mapIso s.iso.symm).hom)

instance isAffineHom_schemeProj [IsAffineHom p] (s : Solution D) : IsAffineHom s.schemeProj := by
  have : IsAffineHom (pullback.fst s.obj.X.hom p) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  unfold schemeProj
  infer_instance

/-- Along an affine morphism, every point of the given group lies in an affine open stable
under the datum, namely the inverse image of an affine open of the descended group. -/
theorem exists_stable_affine (s : Solution D) [IsAffineHom p] (x : G.X.left) :
    ∃ W : G.X.left.Opens, x ∈ W ∧ D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W ∧ IsAffineOpen W := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := s.schemeProj x)
    (U := ⊤) trivial
  exact ⟨s.schemeProj ⁻¹ᵁ V, hxV, s.preimage_source_eq V, hV.preimage s.schemeProj⟩

end Solution

/-- Effective descent of smooth group schemes along faithfully flat extensions of discrete
valuation rings yields covers by quasi-affine (indeed affine) opens stable under the datum. -/
theorem dvrSmoothStableQuasiAffineCover_of_descent
    (h : DvrSmoothGroupSchemeDescentStatement.{u}) :
    DvrSmoothStableQuasiAffineCoverStatement.{u} := by
  intro R R' _ _ _ _ _ _ _ _ G hs hsep hlft hqc D x
  obtain ⟨s, -⟩ := h R R' G hs hsep hlft hqc D
  obtain ⟨W, hxW, hW, haff⟩ := s.exists_stable_affine x
  have : IsAffine W.toScheme := haff
  exact ⟨W, hxW, hW, inferInstance⟩

end Langlands.GroupScheme.Descent
