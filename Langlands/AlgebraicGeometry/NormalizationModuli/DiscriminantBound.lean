import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Langlands.AlgebraicGeometry.NormalizationModuli.Admissible
import Langlands.AlgebraicGeometry.NormalizationModuli.ScalarSeparation
import StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.PushforwardCokernelVanishing

/-! # The discriminant bounds finite flat modifications -/

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

section Algebra

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]

/-- Kernel and image conditions for a ring homomorphism to become bijective
after inverting a single element. -/
def IsIsoAfterInverting (g : B →+* C) (r : B) : Prop :=
  (∀ a : B, g a = 0 → ∃ n : ℕ, r ^ n * a = 0) ∧
  (∀ a : C, ∃ b : B, ∃ n : ℕ, g b = g r ^ n * a)

theorem discriminant_bound_of_local_iso (f : R →+* B) (g : B →+* C) {d : R}
    (hd : IsBasisDiscriminant f d) (hf : (g.comp f).Finite) (hfl : (g.comp f).Flat)
    (hfp : (g.comp f).FinitePresentation) {P : R → Prop} (hP : SeparatingScalars P)
    (h : ∀ r, P r → IsIsoAfterInverting g (f r)) :
    Function.Injective g ∧ ∀ c : C, g (f d) * c ∈ Set.range g := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  have : Module.Finite R C := hf
  have : Module.Flat R C := hfl
  have : Algebra.FinitePresentation R C := hfp
  have : Module.FinitePresentation R C := Module.FinitePresentation.of_finite_of_finitePresentation R C
  have : Module.Projective R C := Module.Flat.projective_of_finitePresentation
  let φ : B →ₐ[R] C := ⟨g, fun _ => rfl⟩
  refine hP.discr_bound φ hd ?_ ?_
  · intro r hr x y e
    obtain ⟨n, hn⟩ := (h r hr).1 (x - y) (by rw [map_sub, sub_eq_zero]; exact e)
    rw [mul_sub, sub_eq_zero] at hn
    refine ⟨n, ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, map_pow]
    exact hn
  · intro r hr c
    obtain ⟨b, n, hn⟩ := (h r hr).2 c
    refine ⟨n, b, ?_⟩
    rw [Algebra.smul_def, map_pow]
    exact hn

end Algebra

variable {X Y Z S : Scheme.{u}} {q : Y ⟶ X} {ξ : Z ⟶ Y} {p : X ⟶ S} {I : X.IdealSheafData}

lemma isIsoAfterInverting_app [IsAffineHom ξ] (V : Y.affineOpens) (r : Γ(Y, V.1))
    [IsIso (ξ.app (Y.basicOpen r))] : IsIsoAfterInverting (ξ.app V.1).hom r := by
  have h : IsIso (ξ.appLE (Y.basicOpen r) (Z.basicOpen (ξ.appLE V.1 (ξ ⁻¹ᵁ V.1) le_rfl r))
      (by simp [Scheme.Hom.appLE_eq_app])) := by
    have aux (W : Z.Opens) (e : W = ξ ⁻¹ᵁ Y.basicOpen r) :
        IsIso (ξ.appLE (Y.basicOpen r) W e.le) := by
      subst W
      rw [Scheme.Hom.appLE_eq_app]
      infer_instance
    exact aux _ (by rw [Scheme.Hom.appLE_eq_app, Scheme.preimage_basicOpen])
  rw [IsAffineOpen.appLE_eq_away_map ξ V.2 (V.2.preimage ξ) le_rfl r] at h
  let := V.2.isLocalization_basicOpen r
  let := (V.2.preimage ξ).isLocalization_basicOpen (ξ.appLE V.1 (ξ ⁻¹ᵁ V.1) le_rfl r)
  have bij {A B : CommRingCat.{u}} {f : A ⟶ B} (i : IsIso f) : Function.Bijective f.hom :=
    ConcreteCategory.bijective_of_isIso f
  have hb := bij h
  rw [Scheme.Hom.app_eq_appLE]
  exact ⟨(IsLocalization.Away.map_injective_iff _ _ _).mp hb.1,
    (IsLocalization.Away.map_surjective_iff _ _ _ _).mp hb.2⟩

/-- Over a smooth family, the discriminant bounds a finite modification
flat and locally of finite presentation over the smooth target if it is
an isomorphism over a fibrewise dense open of the target. -/
theorem IsDiscriminantSheaf.localBound [Smooth p] [IsFinite q] [IsFinite ξ]
    [Flat (ξ ≫ q)] [LocallyOfFinitePresentation (ξ ≫ q)] (h : IsDiscriminantSheaf q I)
    (U : Y.Opens) [IsIso (ξ ∣_ U)] (W : X.Opens) (hW : FibreGenerizationDense p W)
    (hle : q ⁻¹ᵁ W ≤ U) : HasLocalBound ξ (I.comap q) := by
  intro y
  obtain ⟨V, hy, d, hd, he⟩ := h (q y)
  refine ⟨⟨_, V.2.preimage q⟩, hy, (q.app V.1).hom d, ?_, ?_⟩
  · rw [ideal_comap_app, he, Ideal.map_span, Set.image_singleton]
  have hf := (ξ ≫ q).finite_app V.1 V.2
  have hfl : ((ξ ≫ q).app V.1).hom.Flat := by
    rw [Scheme.Hom.app_eq_appLE]
    exact (ξ ≫ q).flat_appLE V.2 (V.2.preimage _) le_rfl
  have hfp : ((ξ ≫ q).app V.1).hom.FinitePresentation := by
    rw [Scheme.Hom.app_eq_appLE]
    exact HasRingHomProperty.appLE @LocallyOfFinitePresentation (ξ ≫ q) inferInstance
      V ⟨_, V.2.preimage _⟩ le_rfl
  rw [Scheme.Hom.comp_app] at hf hfl hfp
  refine discriminant_bound_of_local_iso _ (ξ.app (q ⁻¹ᵁ V.1)).hom hd hf hfl hfp
    (separatingScalars_of_dense hW V) ?_
  intro r hr
  have e : Y.basicOpen ((q.app V.1).hom r) ≤ U := by
    change Y.basicOpen (q.app V.1 r) ≤ U
    rw [← Scheme.preimage_basicOpen]
    exact (q.preimage_mono hr).trans hle
  have := Stacks.GlueSquishFactor.isIso_app_of_isIso_morphismRestrict ξ U _ e
  exact isIsoAfterInverting_app ⟨_, V.2.preimage q⟩ _

/-- Admissibility with the discriminant pulled back to the cover. -/
theorem IsDiscriminantSheaf.admissible [Smooth p] [IsFinite q] [Flat q]
    [LocallyOfFinitePresentation q] [IsFinite ξ] [Flat (ξ ≫ q)]
    [LocallyOfFinitePresentation (ξ ≫ q)] (h : IsDiscriminantSheaf q I)
    (hd : IsFiniteRelativeDivisor p I) (U : Y.Opens) [IsIso (ξ ∣_ U)]
    (W : X.Opens) (hW : FibreGenerizationDense p W) (hle : q ⁻¹ᵁ W ≤ U) :
    IsAdmissible (q ≫ p) ξ (I.comap q) := by
  apply (h.localBound U W hW hle).admissible
  rw [← Scheme.IdealSheafData.comap_comp, ← Category.assoc]
  exact (hd.cover (ξ ≫ q)).1


end Langlands.AlgebraicGeometry.NormalizationModuli
