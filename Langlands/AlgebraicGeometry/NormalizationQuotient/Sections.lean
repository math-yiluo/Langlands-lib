import Langlands.AlgebraicGeometry.NormalizationQuotient.Algebra
import Langlands.AlgebraicGeometry.NormalizationQuotient.Support
import Langlands.AlgebraicGeometry.NormalizationQuotient.Fibres
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizeAffine

/-! # Projectivity of sections on a chart containing the support -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.AlgebraicGeometry.NormalizationQuotient
open Modules.QuasicoherentLocal

private lemma finite_quotient_of_ker {R A D : Type u} [CommRing R] [CommRing A] [CommRing D]
    [Algebra R A] (I : Ideal A) (φ : A →+* D) (hs : Function.Surjective φ)
    (hi : RingHom.ker φ = I) (hf : (φ.comp (algebraMap R A)).Finite) :
    Module.Finite R (A ⧸ I) := by
  subst I
  let e := RingHom.quotientKerEquivOfSurjective hs
  have hm := (RingHom.Finite.of_surjective e.symm.toRingHom e.symm.surjective).comp hf
  rw [← RingHom.comp_assoc, RingHom.quotientKerEquivOfSurjective_symm_comp] at hm
  exact RingHom.finite_algebraMap.mp hm

variable {S X Y Z : Scheme.{u}} (y : Y ⟶ S) (ξ : Z ⟶ Y)
    {U : S.Opens} {V : Y.Opens}

private lemma finite_support_algebra (I : Y.IdealSheafData)
    [IsFinite (I.subschemeι ≫ y)] (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (h : V ≤ y ⁻¹ᵁ U) (he : I.subschemeι ⁻¹ᵁ V = (I.subschemeι ≫ y) ⁻¹ᵁ U) :
    letI := (y.appLE U V h).hom.toAlgebra
    Module.Finite Γ(S, U) (Γ(Y, V) ⧸ I.ideal ⟨V, hv⟩) := by
  let := (y.appLE U V h).hom.toAlgebra
  refine finite_quotient_of_ker _ (I.subschemeι.app V).hom
    (I.subschemeι_app_surjective ⟨V, hv⟩) (I.ker_subschemeι_app ⟨V, hv⟩) ?_
  simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE,
    Scheme.Hom.appLE_comp_appLE]
  suffices ∀ (W : I.subscheme.Opens) (e : W = (I.subschemeι ≫ y) ⁻¹ᵁ U),
      ((I.subschemeι ≫ y).appLE U W e.le).hom.Finite from this _ he
  rintro _ rfl
  rw [← Scheme.Hom.app_eq_appLE]
  exact (I.subschemeι ≫ y).finite_app U hu

lemma projective_sections [IsFinite ξ] [Surjective ξ] [IsProper y] [GeometricallyReduced y]
    [Smooth (ξ ≫ y)] [IsFinite ((supportIdeal ξ).subschemeι ≫ y)]
    (hu : IsAffineOpen U) (hv : IsAffineOpen V) (h : V ≤ y ⁻¹ᵁ U)
    (he : (supportIdeal ξ).subschemeι ⁻¹ᵁ V = ((supportIdeal ξ).subschemeι ≫ y) ⁻¹ᵁ U) :
    letI := Module.compHom Γ(normalizationQuotient ξ, V) (y.appLE U V h).hom
    Module.Finite Γ(S, U) Γ(normalizationQuotient ξ, V) ∧
    Module.Projective Γ(S, U) Γ(normalizationQuotient ξ, V) := by
  let W := ξ ⁻¹ᵁ V
  have hw : IsAffineOpen W := hv.preimage ξ
  have h' : W ≤ (ξ ≫ y) ⁻¹ᵁ U := fun _ hx => h hx
  let := (y.appLE U V h).hom.toAlgebra
  let := (ξ.app V).hom.toAlgebra
  let := ((ξ ≫ y).appLE U W h').hom.toAlgebra
  have : IsScalarTower Γ(S, U) Γ(Y, V) Γ(Z, W) := by
    apply IsScalarTower.of_algebraMap_eq'
    simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.appLE_comp_appLE]
    rfl
  let Q := normalizationQuotient ξ
  let := Module.compHom Γ(Q, V) (y.appLE U V h).hom
  have : IsScalarTower Γ(S, U) Γ(Y, V) Γ(Q, V) := IsScalarTower.of_compHom _ _ _
  have : Algebra.FiniteType Γ(S, U) Γ(Y, V) := y.finiteType_appLE hu hv h
  have : Module.Finite Γ(Y, V) Γ(Z, W) := ξ.finite_app V hv
  have : Algebra.FinitePresentation Γ(S, U) Γ(Z, W) :=
    (ξ ≫ y).finitePresentation_appLE hu hw h'
  have : Module.Flat Γ(S, U) Γ(Z, W) := (ξ ≫ y).flat_appLE hu hw h'
  have : Module.Finite Γ(S, U) (Γ(Y, V) ⧸ Module.annihilator Γ(Y, V) Γ(Q, V)) :=
    finite_support_algebra y (supportIdeal ξ) hu hv h he
  have := isQuasicoherent_pushforward ξ (SheafOfModules.unit Z.ringCatSheaf)
  let g : Γ(Z, W) →ₗ[Γ(Y, V)] Γ(Q, V) := ((normalizationQuotientπ ξ).val.app (.op V)).hom
  have hex : Function.Exact (Algebra.linearMap Γ(Y, V) Γ(Z, W)) g :=
    Stacks.Algebraization.affine_sections_cokernel_exact (structureToPushforward ξ) ⟨V, hv⟩
  have hg : Function.Surjective g := by
    have : Epi (normalizationQuotientπ ξ) := by unfold normalizationQuotientπ; infer_instance
    exact surjective_app_of_epi (normalizationQuotientπ ξ) V hv
  have := finitePresentation_cokernel Γ(S, U) g hex hg
  refine ⟨inferInstance, projective_of_injective_fibres
    ((Algebra.linearMap Γ(Y, V) Γ(Z, W)).restrictScalars Γ(S, U))
    (g.restrictScalars Γ(S, U)) hex hg ?_⟩
  intro K _ _
  have hr : _root_.IsReduced (K ⊗[Γ(S, U)] Γ(Y, V)) := reduced_tensor y hu hv h K
  exact injective_tensor (surjective_spec_app ξ hv) K

end Langlands.AlgebraicGeometry.NormalizationQuotient
