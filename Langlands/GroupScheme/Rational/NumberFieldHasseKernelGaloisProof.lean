import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGaloisLocal

/-! # Proof of the Galois description of everywhere locally trivial torsor classes -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Opposite
open Langlands.Endoscopy Langlands.Galois
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.NumberFieldHasseKernelGaloisProof

open NumberFieldHasseKernel GaloisCocycle NumberFieldHasseKernelGaloisLevel
  NumberFieldHasseKernelGaloisLocal

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The Galois condition at a place, in the form of a Galois coboundary over the algebraic
closure of the completion. -/
theorem galois_of_isLocallyTrivialAt (K : Type) [Field K] [Algebra F K]
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
    (E : IntermediateField F (AlgebraicClosure F)) [IsGalois F E] (θ : Cocycle G (cover F E))
    (h : IsLocallyTrivialAt G K j
      (TwistedConjugacy.schemeValues (θ.refine (coverMap F E (AlgebraicClosure F))))) :
    letI : Algebra E (AlgebraicClosure K) := (j.comp (IsScalarTower.toAlgHom F E _)).toAlgebra
    haveI : IsScalarTower F E (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun x =>
      ((j.comp (IsScalarTower.toAlgHom F E _)).commutes x).symm
    ∃ x : G.affinePoints (CommAlgCat.of F (AlgebraicClosure K)),
      ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
        GaloisPoint.relativeExtend F E (AlgebraicClosure K) G
            (value θ ((σ.restrictScalars F).restrictNormal E)) =
          x * (GaloisPoint.conjugate F (AlgebraicClosure K) G (σ.restrictScalars F) x)⁻¹ := by
  let _ : Algebra E (AlgebraicClosure K) := (j.comp (IsScalarTower.toAlgHom F E _)).toAlgebra
  have : IsScalarTower F E (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun x =>
    ((j.comp (IsScalarTower.toAlgHom F E _)).commutes x).symm
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun σ => ?_⟩
  have hσ := hx σ
  change Lie.affineMap G j (value (θ.refine (coverMap F E (AlgebraicClosure F)))
    (decompositionMonoidHom K j σ)) = _ at hσ
  rw [value_refine, affineMap_relativeExtend, restrictNormal_decompositionMonoidHom] at hσ
  exact hσ

/-- **Local triviality from the Galois condition** at a place. -/
theorem isTrivial_of_isLocallyTrivialAt [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (K : Type) [Field K] [Algebra F K] (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E]
    (θ : Cocycle G (cover F E))
    (h : IsLocallyTrivialAt G K j
      (TwistedConjugacy.schemeValues (θ.refine (coverMap F E (AlgebraicClosure F))))) :
    (θ.baseChangePullback (Spec.algebraMap F K)).IsTrivial := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let _ : Algebra E (AlgebraicClosure K) := (j.comp (IsScalarTower.toAlgHom F E _)).toAlgebra
  have : IsScalarTower F E (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun x =>
    ((j.comp (IsScalarTower.toAlgHom F E _)).commutes x).symm
  obtain ⟨x, hx⟩ := galois_of_isLocallyTrivialAt K j E θ h
  exact isTrivial_of_galois θ x hx

/-- Over an algebraically closed completion the Galois condition holds for every cocycle. -/
theorem isLocallyTrivialAt_of_isAlgClosed (K : Type) [Field K] [Algebra F K] [IsAlgClosed K]
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
    (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints G)) :
    IsLocallyTrivialAt G K j z := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have h1 : z.val 1 = 1 := by
    have h := z.2 1 1
    rw [one_mul, one_smul] at h
    exact (mul_eq_left.mp h.symm)
  refine ⟨1, fun σ => ?_⟩
  obtain rfl := eq_one_of_isAlgClosed σ
  rw [map_one, h1, map_one]
  simp

/-- **Every class of the Galois kernel is a Galois class.** -/
theorem galoisKernel_subset_range [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {c : TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints G)}
    (hc : c ∈ GaloisKernel G) : c ∈ Set.range (galoisClass G) := by
  obtain ⟨z, hzlc, rfl, hfin, hreal⟩ := hc
  obtain ⟨E, _, _, hE⟩ := exists_level_of_isLocallyConstant z hzlc
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hcoc : ∀ σ τ, z.val (σ * τ) =
      z.val σ * GaloisPoint.conjugate F (AlgebraicClosure F) G σ (z.val τ) := fun σ τ => z.2 σ τ
  let v := GaloisCocycleTowerRecovery.value F E (AlgebraicClosure F) G z.val hcoc hE
  let θ : Cocycle G (cover F E) := GaloisCocycle.ofValues v
    (GaloisCocycleTowerRecovery.value_mul F E (AlgebraicClosure F) G z.val hcoc hE)
  have hval : TwistedConjugacy.schemeValues (θ.refine (coverMap F E (AlgebraicClosure F))) = z := by
    apply Subtype.ext
    funext σ
    change value (θ.refine (coverMap F E (AlgebraicClosure F))) σ = z.val σ
    rw [value_refine, value_ofValues, GaloisCocycleTowerRecovery.extend_value]
  have hθ : θ.LocallyTrivial := by
    rintro (w | v)
    · by_cases hw : w.IsReal
      · have h := hreal w hw
        rw [← hval] at h
        exact isTrivial_of_isLocallyTrivialAt w.Completion
          ((PlaceEmbeddings.standard F).infinite w) E θ h
      · have : IsAlgClosed w.Completion := IsAlgClosed.of_ringEquiv ℂ _
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (InfinitePlace.not_isReal_iff_isComplex.mp hw)).symm
        exact isTrivial_of_isLocallyTrivialAt w.Completion
          ((PlaceEmbeddings.standard F).infinite w) E θ (isLocallyTrivialAt_of_isAlgClosed _ _ _)
    · have h := hfin v
      rw [← hval] at h
      exact isTrivial_of_isLocallyTrivialAt (v.adicCompletion F)
        ((PlaceEmbeddings.standard F).finite v) E θ h
  refine ⟨NumberFieldHasseKernel.mk (θ.refine (coverMap F E (AlgebraicClosure F)))
    (hθ.refine _), ?_⟩
  rw [galoisClass_mk_of_cohomologous _ _ _ (Cocycle.Cohomologous.refl _), hval]

end Langlands.GroupScheme.NumberFieldHasseKernelGaloisProof

namespace Langlands.GroupScheme

/-- **The Galois description of everywhere locally trivial torsor classes.** For a smooth
affine group over a number field, the Galois class identifies `ker¹(F, G)` with the Galois
kernel. -/
theorem numberFieldHasseKernelGalois : NumberFieldHasseKernelGaloisStatement := by
  intro F _ _ G _ _
  exact ⟨NumberFieldHasseKernelGaloisLevel.galoisClass_injective,
    Set.Subset.antisymm
      (Set.range_subset_iff.mpr NumberFieldHasseKernelGaloisLevel.galoisClass_mem_galoisKernel)
      (fun _ hc => NumberFieldHasseKernelGaloisProof.galoisKernel_subset_range hc)⟩

end Langlands.GroupScheme
