import Langlands.AlgebraicGeometry.NormalizationModuli.BoundedModuli
import StacksFrontier.Homology.TorAmplitude.Termwise
import Mathlib.RingTheory.Flat.Equalizer

/-! # Flatness and finite presentation of the numerator subscheme -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

section Algebra

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- If a submodule inclusion factors an injection with flat cokernel, its
own cokernel is flat provided the ambient module is flat. -/
private lemma flat_quotient_of_composite [Module A B] [Module A C] [Module.Flat A B]
    (I : Submodule A B) (g : B →ₗ[A] C) (hg : Function.Injective g)
    (K : Submodule A C) [Module.Flat A (C ⧸ K)] (he : Function.Exact (g ∘ₗ I.subtype) K.mkQ) :
    Module.Flat A (B ⧸ I) := by
  apply StacksDraft.TorAmplitude.Termwise.flat_quotient_of_rTensor_subtype_injective
  intro M _ _
  have hi := LinearMap.lTensor_injective_of_exact_of_flat K.mkQ K.mkQ_surjective
    (g ∘ₗ I.subtype) (hg.comp I.subtype_injective) he M
  rw [LinearMap.lTensor_comp] at hi
  have eq : I.subtype.rTensor M = (TensorProduct.comm A M B).toLinearMap ∘ₗ
      I.subtype.lTensor M ∘ₗ (TensorProduct.comm A I M).toLinearMap := by
    ext x a
    simp
  rw [eq]
  have inj : Function.Injective (I.subtype.lTensor M) := fun _ _ e => hi (congrArg (g.lTensor M) e)
  exact (TensorProduct.comm A M B).injective.comp
    (inj.comp (TensorProduct.comm A I M).injective)

variable [Algebra B C] {d : B} {I : Ideal B}

theorem IsBounded.fg (h : IsBounded (algebraMap B C) d I) [Module.Finite B C] : I.FG := by
  obtain ⟨e, -⟩ := h.exists_linearEquiv
  exact Module.Finite.iff_fg.mp (Module.Finite.of_surjective e.toLinearMap e.surjective)

/-- Recover flatness of the quotient by the numerator from flatness of the
quotient by the pulled-back denominator. -/
theorem IsBounded.flat_numerator (A : Type u) [CommRing A] [Algebra A B] [Algebra A C]
    [IsScalarTower A B C] (h : IsBounded (algebraMap B C) d I) [Module.Flat A B]
    [Module.Flat A (C ⧸ Ideal.span {algebraMap B C d})] : Module.Flat A (B ⧸ I) := by
  let g := (Algebra.linearMap B C).restrictScalars A
  let K : Ideal C := Ideal.span {algebraMap B C d}
  have : Module.Flat A (C ⧸ K.restrictScalars A) :=
    inferInstanceAs (Module.Flat A (C ⧸ Ideal.span {algebraMap B C d}))
  refine flat_quotient_of_composite (I.restrictScalars A) g h.injective (K.restrictScalars A) ?_
  rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  ext c
  rw [LinearMap.mem_range]
  change c ∈ Ideal.span {algebraMap B C d} ↔ ∃ b : I, algebraMap B C b = c
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨b, hb⟩ := h.bound z
    exact ⟨⟨b, h.numerators.le (mem_numeratorIdeal.mpr ⟨z, hb⟩)⟩, hb⟩
  · rintro ⟨b, rfl⟩
    exact mem_numeratorIdeal.mp (h.numerators.ge b.property)

end Algebra

open Picard Picard.RelativeEffectiveCartierLocus Picard.PicardHilbertPiecesReduction

namespace IsBoundedMap

variable {X Z S : Scheme.{u}} {ξ : Z ⟶ X} {I J : X.IdealSheafData} {f : X ⟶ S}

theorem fp_numerator (h : IsBoundedMap ξ J I) [IsFinite ξ] :
    LocallyOfFinitePresentation I.subschemeι := by
  have hQ : RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.FinitePresentation := by
    exact (RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation) hQ]
  intro z
  obtain ⟨U, hz, d, -, hb⟩ := h.chart (I.subschemeι z)
  refine ⟨U, ⟨_, U.2.preimage I.subschemeι⟩, hz, le_rfl, ?_⟩
  rw [Scheme.Hom.appLE_eq_app]
  apply RingHom.FinitePresentation.of_surjective _ (I.subschemeι_app_surjective U)
  rw [I.ker_subschemeι_app U]
  let := (ξ.app U.1).hom.toAlgebra
  have : Module.Finite Γ(X, U.1) Γ(Z, ξ ⁻¹ᵁ U.1) := ξ.finite_app U.1 U.2
  exact IsBounded.fg (C := Γ(Z, ξ ⁻¹ᵁ U.1)) hb

theorem flat_numerator (h : IsBoundedMap ξ J I) [Flat f]
    [Flat ((J.comap ξ).subschemeι ≫ ξ ≫ f)] : Flat (I.subschemeι ≫ f) := by
  have := h.affine
  refine LocalEquationCartier.flat_subscheme_of_local _ _ fun x => ?_
  obtain ⟨V, W, hx, e, d, hd, hb⟩ := h.chart_over f x
  refine ⟨V, W, hx, e, ?_⟩
  have ht := flat_quotient (J.comap ξ) V ⟨_, W.2.preimage ξ⟩ (q := ξ ≫ f) (fun _ hy => e hy)
  have he : (ξ ≫ f).appLE V.1 (ξ ⁻¹ᵁ W.1) (fun _ hy => e hy) =
      f.appLE V.1 W.1 e ≫ ξ.app W.1 := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  rw [ideal_comap_app, hd, Ideal.map_span, Set.image_singleton, he, CommRingCat.hom_comp] at ht
  let := (f.appLE V.1 W.1 e).hom.toAlgebra
  let := (ξ.app W.1).hom.toAlgebra
  let := ((ξ.app W.1).hom.comp (f.appLE V.1 W.1 e).hom).toAlgebra
  have : IsScalarTower Γ(S, V.1) Γ(X, W.1) Γ(Z, ξ ⁻¹ᵁ W.1) := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat Γ(S, V.1) Γ(X, W.1) := HasRingHomProperty.appLE @Flat f inferInstance V W e
  have : Module.Flat Γ(S, V.1) (Γ(Z, ξ ⁻¹ᵁ W.1) ⧸ Ideal.span {(ξ.app W.1).hom d}) := ht
  exact IsBounded.flat_numerator Γ(S, V.1) (C := Γ(Z, ξ ⁻¹ᵁ W.1)) hb

/-- A finite bounded map is admissible if the pulled-back divisor is flat
and the ambient family is flat and locally of finite presentation. -/
theorem admissible (h : IsBoundedMap ξ J I) [IsFinite ξ] [Flat f] [LocallyOfFinitePresentation f]
    [Flat ((J.comap ξ).subschemeι ≫ ξ ≫ f)] : IsAdmissible f ξ J := by
  have := h.fp_numerator
  exact ⟨I, h, h.flat_numerator, inferInstance⟩

end IsBoundedMap

variable {X Z S : Scheme.{u}} {ξ : Z ⟶ X} {J : X.IdealSheafData} {f : X ⟶ S}

/-- The local inclusion of algebras and the denominator bound, before
specifying the numerator or checking regularity on the source. -/
def HasLocalBound (ξ : Z ⟶ X) (J : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ d : Γ(X, U.1),
    J.ideal U = Ideal.span {d} ∧ Function.Injective (ξ.app U.1).hom ∧
      ∀ c : Γ(Z, ξ ⁻¹ᵁ U.1), (ξ.app U.1).hom d * c ∈ Set.range (ξ.app U.1).hom

theorem HasLocalBound.admissible (h : HasLocalBound ξ J) [IsFinite ξ] [Flat f]
    [LocallyOfFinitePresentation f] (hc : IsRelativeEffectiveCartierIdeal (ξ ≫ f) (J.comap ξ)) :
    IsAdmissible f ξ J := by
  have := hc.2
  refine IsBoundedMap.admissible (I := (J.comap ξ).map ξ) ⟨inferInstance, fun x => ?_⟩
  obtain ⟨U, hx, d, hd, hi, hb⟩ := h x
  refine ⟨U, hx, d, hd, hi, ?_, hb, (numerator_app U hd).symm⟩
  apply regular_of_le_span hc.1 ⟨_, U.2.preimage ξ⟩
  rw [ideal_comap_app, hd, Ideal.map_span, Set.image_singleton]


end Langlands.AlgebraicGeometry.NormalizationModuli
