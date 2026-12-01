import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPoincareMarkedLifting

/-! # The polarization comparison from the filtered Poincaré tensor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable (P : Prerequisites.{u})

/-- The filtered Poincaré tensors give the perfect polarization pairing, its
specialization, Rosati adjunction, and the marked lifting criterion. -/
theorem artinianPolarizationCohomology_of_poincareTensor (h : ArtinianPoincareTensorStatement P) :
    ArtinianPolarizationCohomologyStatement P := by
  intro R _ _ _ _ I _ hI _ A U _ W lam hp
  obtain ⟨dual, tensor, ht, hf, ht₀, hf₀, hswap, hfun, hmark⟩ := h R I hI
  let D := dual A
  let a := D.quotientPolarization I W lam
  have ha : IsIsogeny a := D.quotientPolarization_isIsogeny I W lam hp
  let L : D.cohomology ≃ₗ[R] H1 A.X.hom U := deRhamPullbackIsoOfIsogeny hI U D.cover ha
  let L₀ := specializedDeRhamIsoOfIsogeny hI U D.cover ha
  let E := deRhamH1QuotientEquiv hI A U
  let G := deRhamH1QuotientEquiv hI D.abelian D.cover
  let t := tensor A U
  let t₀ := ArtinianPoincareTensorFamily.onQuotient I hI tensor A U
  let B := tensor.polarizationPairing hI ht U W lam hp
  let B₀ := inverseTensorPairing t₀ (ht₀ A U W lam hp) L₀
  let red := scalarPullbackH1 A.X.hom (R ⧸ I) U
  let F₀ := hodgeF1 (scalarStructure A.X.hom (R ⧸ I)) (scalarAffineCover A.X.hom (R ⧸ I) U)
  let D₀ := hodgeF1 (scalarStructure D.abelian.X.hom (R ⧸ I))
    (scalarAffineCover D.abelian.X.hom (R ⧸ I) D.cover)
  have hB (x y : H1 A.X.hom U) : B x y = -B y x := tensor.polarizationPairing_skew hI ht hswap U W lam hp x y
  have hL (z : D.cohomology) : L₀ (G ((1 : R ⧸ I) ⊗ₜ[R] z)) = E ((1 : R ⧸ I) ⊗ₜ[R] L z) := by
    change specializedDeRhamIsoOfIsogeny hI U D.cover ha
      (deRhamH1QuotientEquiv hI D.abelian D.cover ((1 : R ⧸ I) ⊗ₜ[R] z)) =
      deRhamH1QuotientEquiv hI A U ((1 : R ⧸ I) ⊗ₜ[R] L z)
    rw [deRhamH1QuotientEquiv_one_tmul, deRhamH1QuotientEquiv_one_tmul]
    exact scalarPullbackH1_deRhamPullbackIsoOfIsogeny hI U D.cover ha z
  have hRed (x y : H1 A.X.hom U) : B₀ (red x) (red y) = Ideal.Quotient.mk I (B x y) := by
    change B₀ (scalarPullbackH1 A.X.hom (R ⧸ I) U x) (scalarPullbackH1 A.X.hom (R ⧸ I) U y) = _
    rw [← deRhamH1QuotientEquiv_one_tmul hI A U x, ← deRhamH1QuotientEquiv_one_tmul hI A U y]
    exact inverseTensorPairing_baseChange E G t (ht A U W lam hp) L (ht₀ A U W lam hp) L₀ hL x y
  have hB₀ (x y : H1 (scalarStructure A.X.hom (R ⧸ I)) (scalarAffineCover A.X.hom (R ⧸ I) U)) :
      B₀ x y = -B₀ y x := by
    obtain ⟨x, rfl⟩ := scalarPullbackH1_surjective_of_squareZero hI A U x
    obtain ⟨y, rfl⟩ := scalarPullbackH1_surjective_of_squareZero hI A U y
    change B₀ (red x) (red y) = -B₀ (red y) (red x)
    rw [hRed, hRed, hB, map_neg]
  have hLag (y : H1 (scalarStructure A.X.hom (R ⧸ I)) (scalarAffineCover A.X.hom (R ⧸ I) U)) :
      y ∈ F₀ ↔ ∀ x ∈ F₀, B₀ x y = 0 := by
    have hIso : L₀ (L₀.symm y) ∈ F₀ ↔ L₀.symm y ∈ D₀ :=
      specializedDeRhamIsoOfIsogeny_mem_hodge_iff hI U D.cover ha (L₀.symm y)
    rw [LinearEquiv.apply_symm_apply] at hIso
    have hAnn : tensorContraction t₀ (B₀ y) ∈ D₀ ↔ ∀ x ∈ F₀, B₀ y x = 0 := hf₀ A U W lam hp (B₀ y)
    change tensorContraction t₀ (inverseTensorPairing t₀ (ht₀ A U W lam hp) L₀ y) ∈ D₀ ↔ _ at hAnn
    rw [tensorContraction_inverseTensorPairing] at hAnn
    rw [hIso.trans hAnn]
    constructor
    · intro hy x hx
      rw [hB₀ x y, hy x hx, neg_zero]
    · intro hy x hx
      rw [hB₀ y x, hy x hx, neg_zero]
  refine ⟨B, B₀, hB, hB₀, hRed, hLag, ?_, ?_⟩
  · intro g k he x y
    let gp := deRhamRationalPullback (A := A) (B := A) hI U U g
    let kp := deRhamRationalPullback (A := A) (B := A) hI U U k
    let kd := deRhamRationalPullback (A := D.abelian) (B := D.abelian) hI D.cover D.cover
      (D.quotientDualEndomorphism I W k)
    have hTensor : TensorProduct.map kp LinearMap.id t = TensorProduct.map LinearMap.id kd t := hfun A U W k
    have hEq : gp.comp L.toLinearMap = L.toLinearMap.comp kd := by
      have hComp := congrArg (deRhamRationalPullback (A := A) (B := D.abelian) hI U D.cover)
        (D.quotientPolarization_dual_relation I W lam g k he)
      rw [deRhamRationalPullback_comp (A := A) (B := A) (C := D.abelian) hI U U D.cover,
        deRhamRationalPullback_comp (A := A) (B := D.abelian) (C := D.abelian) hI U D.cover D.cover] at hComp
      simp only [deRhamRationalPullback_ofHom] at hComp
      exact hComp
    exact inverseTensorPairing_adjoint t (ht A U W lam hp) L gp kp kd hTensor hEq x y
  · intro A' e U' _ F hF
    exact exists_markedPolarizationLift_of_poincareTensor hI tensor ht hf hswap hmark U W lam hp A' e U' hF

end Langlands.AbelianScheme.PolarizedFiniteLevel
