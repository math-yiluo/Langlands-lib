import Langlands.AlgebraicGeometry.CurveNormalization
import StacksFrontier.AlgebraicGeometry.BirationalDenseOpenIso.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Components
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Basic
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne

/-!
# Comparison and uniqueness of finite normalizations
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace Langlands.AlgebraicGeometry

variable {Y Z : Scheme.{u}} [IsNoetherian Y] {ξ : Z ⟶ Y}

/-- Density on both sides puts every component generic point in the isomorphism locus. -/
theorem IsCurveNormalization.isBirational (h : IsCurveNormalization ξ) : IsBirational ξ := by
  obtain ⟨hfin, _, U, hU, hpre, hiso⟩ := h
  have : IsNoetherian Z := stacks_isNoetherian_of_locallyOfFiniteType ξ
  exact isBirational_of_isIso_morphismRestrict ξ U hiso
    (fun _ hx ↦ genericPoints_mem_dense_open (ξ ⁻¹ᵁ U).isOpen hpre hx)
    (fun _ hy ↦ genericPoints_mem_dense_open U.isOpen hU hy)

/-- Over a reduced Noetherian target, the dense-open and birational descriptions agree. -/
theorem isCurveNormalization_iff [IsReduced Y] (ξ : Z ⟶ Y) :
    IsCurveNormalization ξ ↔ IsFinite ξ ∧ IsNormal Z ∧ IsBirational ξ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.isBirational⟩, ?_⟩
  rintro ⟨hfin, hnormal, hbir⟩
  have : IsNoetherian Z := stacks_isNoetherian_of_locallyOfFiniteType ξ
  have : Finite (irreducibleComponents Z) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  have : Finite (irreducibleComponents Y) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  obtain ⟨U, hU, hiso⟩ := exists_dense_open_isIso_morphismRestrict_of_isIntegralHom ξ hbir
    (.inl ⟨inferInstance, inferInstance⟩)
  refine ⟨hfin, hnormal, U, hU, ?_, hiso⟩
  apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := Z))).mono
  exact fun _ hx ↦ genericPoints_mem_dense_open U.isOpen hU (hbir.bijOn.mapsTo hx)

/-- Transfer the universal property of the normalization scheme to the given finite map. -/
theorem IsCurveNormalization.existsUnique_lift (h : IsCurveNormalization ξ)
    {T : Scheme.{u}} [IsNormal T] (f : T ⟶ Y)
    (hf : ∀ η : genericPoints T, f η.1 ∈ genericPoints Y) :
    ∃! g : T ⟶ Z, g ≫ ξ = f := by
  have : IsFinite ξ := h.1
  have : IsNormal Z := h.2.1
  have : IsNoetherian Z := stacks_isNoetherian_of_locallyOfFiniteType ξ
  have hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite :=
    fun U _ ↦ NoetherianSpace.finite_irreducibleComponents (α := (U : Set Y))
  obtain ⟨e, he⟩ := Scheme.exists_iso_normalizationScheme_of_isIntegralHom_of_isBirational hY ξ
    (fun U _ ↦ NoetherianSpace.finite_irreducibleComponents (α := (ξ ⁻¹ᵁ U : Set Z)))
    (fun U _ ↦ h.isBirational.morphismRestrict U)
  obtain ⟨g, hg, huniq⟩ := Scheme.existsUnique_lift_normalization hY f hf
  refine ⟨g ≫ e.inv, ?_, fun k hk ↦ ?_⟩
  · change (g ≫ e.inv) ≫ ξ = f
    rw [← he, Category.assoc, e.inv_hom_id_assoc, hg]
  · apply (cancel_mono e.hom).mp
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    apply huniq
    rw [Category.assoc, he]
    exact hk

/-- The two lifts over the base are inverse by uniqueness applied to the structure maps. -/
theorem IsCurveNormalization.existsUnique_iso (h : IsCurveNormalization ξ)
    {Z' : Scheme.{u}} {ξ' : Z' ⟶ Y} (h' : IsCurveNormalization ξ') :
    ∃! e : Z ≅ Z', e.hom ≫ ξ' = ξ := by
  have : IsNormal Z := h.2.1
  have : IsNormal Z' := h'.2.1
  have hξ := fun η : genericPoints Z ↦ h.isBirational.bijOn.mapsTo η.2
  have hξ' := fun η : genericPoints Z' ↦ h'.isBirational.bijOn.mapsTo η.2
  obtain ⟨a, ha, huniq⟩ := h'.existsUnique_lift ξ hξ
  obtain ⟨b, hb, _⟩ := h.existsUnique_lift ξ' hξ'
  have hab : a ≫ b = 𝟙 Z := (h.existsUnique_lift ξ hξ).unique
    (by rw [Category.assoc, hb, ha]) (Category.id_comp ξ)
  have hba : b ≫ a = 𝟙 Z' := (h'.existsUnique_lift ξ' hξ').unique
    (by rw [Category.assoc, ha, hb]) (Category.id_comp ξ')
  exact ⟨⟨a, b, hab, hba⟩, ha, fun e he ↦ Iso.ext (huniq e.hom he)⟩

/-- Characterization, lifting and uniqueness for finite normalizations. -/
theorem curveNormalization : CurveNormalizationStatement.{u} := by
  intro Y _ _ Z ξ
  exact ⟨isCurveNormalization_iff ξ, fun h ↦
    ⟨fun _ _ f hf ↦ h.existsUnique_lift f hf, fun _ _ h' ↦ h.existsUnique_iso h'⟩⟩

end Langlands.AlgebraicGeometry
