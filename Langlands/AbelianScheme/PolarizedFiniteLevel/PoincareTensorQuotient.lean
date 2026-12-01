import Langlands.AbelianScheme.PolarizedFiniteLevel.PoincareTensorPerfect
import Langlands.Algebra.PerfectTensorQuotient

/-! # The Poincaré tensor on the square-zero quotient and the filtered tensor statement -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.Algebra
open Langlands.Algebra.IdealTensorRelation (one_tmul_eq_zero_iff)

variable (P : Prerequisites.{u}) {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [Algebra ℚ R] (dual : ArtinianPoincareDualFamily (R := R) P)
  (I : Ideal R) [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)

set_option maxHeartbeats 4000000 in
/-- The Poincaré tensor stays perfect on the square-zero quotient, for abelian
schemes whose reduction is polarized. -/
theorem poincareTensorOf_quotientPerfect : (poincareTensorOf dual).QuotientPerfect I hI := by
  intro A U _ W lam hp
  let D := dual A
  obtain ⟨hMf, hMfree, -⟩ := deRhamH1_finite_free_and_rank A U
  obtain ⟨hNf, hNfree, -⟩ := deRhamH1_finite_free_and_rank D.abelian D.cover
  have ha := D.quotientPolarization_isIsogeny I W lam hp
  have hrankMN : Module.finrank R (H1 A.X.hom U) = Module.finrank R D.cohomology :=
    (deRhamPullbackIsoOfIsogeny hI U D.cover ha).finrank_eq.symm
  exact extendPairingTensor_bijective I (deRhamH1QuotientEquiv hI A U)
    (deRhamH1QuotientEquiv hI D.abelian D.cover) (poincareTensorOf dual A U) hrankMN
    (poincareTensorOf_perfect P dual I hI A U W lam hp)

set_option maxHeartbeats 4000000 in
/-- On the square-zero quotient, the Poincaré tensor identifies the annihilator of
the Hodge step with the Hodge step of the dual, for abelian schemes whose reduction
is polarized. -/
theorem poincareTensorOf_quotientHodgeCompatible :
    (poincareTensorOf dual).QuotientHodgeCompatible I hI := by
  intro A U _ W lam hp φ'
  let D := dual A
  let t := poincareTensorOf dual A U
  let E := deRhamH1QuotientEquiv hI A U
  let G := deRhamH1QuotientEquiv hI D.abelian D.cover
  obtain ⟨hMf, hMfree, -⟩ := deRhamH1_finite_free_and_rank A U
  obtain ⟨β, h₁, hβ⟩ := poincareTensorOf_functionBlock P dual I hI A U W lam hp
  have hC := poincareTensorOf_perfect P dual I hI A U W lam hp
  obtain ⟨φ, rfl⟩ := exists_extendFunctional_eq I E φ'
  have hcontr : tensorContraction (ArtinianPoincareTensorFamily.onQuotient I hI
      (poincareTensorOf dual) A U) (extendFunctional E φ) =
      scalarPullbackH1 D.abelian.X.hom (R ⧸ I) D.cover (tensorContraction t φ) :=
    (tensorContraction_extendPairingTensor E G t φ).trans
      (deRhamH1QuotientEquiv_one_tmul hI D.abelian D.cover _)
  rw [hcontr]
  have hvan : (∀ x ∈ hodgeF1 (scalarStructure A.X.hom (R ⧸ I))
      (scalarAffineCover A.X.hom (R ⧸ I) U), extendFunctional E φ x = 0) ↔
      ∀ a : closedForms A.X.hom U, φ (closedFormClass A.X.hom U a) ∈ I := by
    constructor
    · intro h a
      have hx := h (scalarPullbackH1 A.X.hom (R ⧸ I) U (closedFormClass A.X.hom U a)) (by
        rw [scalarPullbackH1_closedFormClass]
        exact ⟨_, rfl⟩)
      rw [← deRhamH1QuotientEquiv_one_tmul hI A U, extendFunctional_one_tmul] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp hx
    · rintro h x ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := quotientPullClosedForms_surjective A U I b
      rw [← scalarPullbackH1_closedFormClass, ← deRhamH1QuotientEquiv_one_tmul hI A U,
        extendFunctional_one_tmul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h a)
  rw [hvan]
  constructor
  · intro hmem a
    obtain ⟨g, hg⟩ := exists_closedFormClass_sub_mem_of_scalarPullbackH1 hI D.abelian D.cover _ hmem
    obtain ⟨ψ, rfl⟩ := hβ.2 g
    have hψ := tensorContraction_comp_quotient (toStructureH1 A.X.hom U)
      (closedFormClass D.abelian.X.hom D.cover) t β h₁ ψ
    have h1 : tensorContraction t (φ - ψ ∘ₗ toStructureH1 A.X.hom U) ∈
        I • (⊤ : Submodule R D.cohomology) := by
      have e1 : tensorContraction t (φ - ψ ∘ₗ toStructureH1 A.X.hom U) =
          tensorContraction t φ - closedFormClass D.abelian.X.hom D.cover (tensorContraction β ψ) :=
        (map_sub _ _ _).trans (congrArg (_ - ·) hψ)
      rw [e1]
      exact hg
    let e := LinearEquiv.ofBijective _ hC
    have h2 : φ - ψ ∘ₗ toStructureH1 A.X.hom U ∈
        I • (⊤ : Submodule R (Module.Dual R (H1 A.X.hom U))) := by
      have h := Submodule.smul_top_le_comap_smul_top I e.symm.toLinearMap h1
      rw [Submodule.mem_comap] at h
      have h' : e.symm.toLinearMap (tensorContraction t (φ - ψ ∘ₗ toStructureH1 A.X.hom U)) =
          φ - ψ ∘ₗ toStructureH1 A.X.hom U := e.symm_apply_apply _
      rwa [h'] at h
    have h3 := mem_of_mem_smul_top I h2 (Module.Dual.eval R _ (closedFormClass A.X.hom U a))
    have h4 : (ψ ∘ₗ toStructureH1 A.X.hom U) (closedFormClass A.X.hom U a) = 0 := by
      rw [LinearMap.comp_apply, ← LinearMap.comp_apply (toStructureH1 _ _),
        (closedFormClass_exact A U).linearMap_comp_eq_zero, LinearMap.zero_apply, map_zero]
    change (φ - ψ ∘ₗ toStructureH1 A.X.hom U) (closedFormClass A.X.hom U a) ∈ I at h3
    rw [LinearMap.sub_apply, h4, sub_zero] at h3
    exact h3
  · intro h
    obtain ⟨p, hp'⟩ := exists_closedFormClass_retraction A U
    let φ₂ : Module.Dual R (H1 A.X.hom U) := (φ ∘ₗ closedFormClass A.X.hom U) ∘ₗ p
    have hφ₂ : φ₂ ∈ I • (⊤ : Submodule R (Module.Dual R (H1 A.X.hom U))) :=
      (mem_smul_top_dual_iff I φ₂).mpr fun x => h (p x)
    have hφ₁ : tensorContraction t (φ - φ₂) ∈
        LinearMap.range (closedFormClass D.abelian.X.hom D.cover) := by
      apply (tensorContraction_mem_range_iff t β hC.1 (toStructureH1_surjective_artinian A U)
        (ker_toStructureH1 A.X.hom U).le (closedFormClass_exact A U).linearMap_comp_eq_zero
        h₁ hβ.2 _).mpr
      rintro x ⟨a, rfl⟩
      change φ (closedFormClass A.X.hom U a) -
        φ (closedFormClass A.X.hom U (p (closedFormClass A.X.hom U a))) = 0
      rw [← LinearMap.comp_apply p, hp', LinearMap.id_apply, sub_self]
    obtain ⟨g, hg⟩ := hφ₁
    have hw : scalarPullbackH1 D.abelian.X.hom (R ⧸ I) D.cover (tensorContraction t φ₂) = 0 := by
      rw [← deRhamH1QuotientEquiv_one_tmul hI D.abelian D.cover, LinearEquiv.map_eq_zero_iff,
        one_tmul_eq_zero_iff]
      exact Submodule.smul_top_le_comap_smul_top I (tensorContraction t) hφ₂
    have hsplit : tensorContraction t φ =
        closedFormClass D.abelian.X.hom D.cover g + tensorContraction t φ₂ :=
      (congrArg (tensorContraction t) (sub_add_cancel φ φ₂).symm).trans
        ((map_add _ _ _).trans (congrArg (· + tensorContraction t φ₂) hg.symm))
    have hfinal : scalarPullbackH1 D.abelian.X.hom (R ⧸ I) D.cover (tensorContraction t φ) =
        closedFormClass (scalarStructure D.abelian.X.hom (R ⧸ I))
          (scalarAffineCover D.abelian.X.hom (R ⧸ I) D.cover)
          (scalarPullClosedForms D.abelian.X.hom (R ⧸ I) D.cover g) :=
      (congrArg _ hsplit).trans ((map_add _ _ _).trans
        ((congrArg (_ + ·) hw).trans ((add_zero _).trans
          (scalarPullbackH1_closedFormClass _ _ _ g))))
    rw [hfinal]
    exact ⟨_, rfl⟩

/-- **Filtered Poincaré tensors.** Over every Artinian local rational base, the
Poincaré tensors of the actual duals are perfect, Hodge compatible, perfect and Hodge
compatible on every square-zero quotient, skew after a reduced polarization,
compatible with dual endomorphisms and preserved by reduced markings. -/
theorem artinianPoincareTensor : ArtinianPoincareTensorStatement P := by
  intro R _ _ _ _ I _ hI
  let dual := artinianPoincareDual P (R := R)
  exact ⟨dual, poincareTensorOf dual, poincareTensorOf_perfect P dual I hI,
    poincareTensorOf_hodgeCompatible P dual I hI, poincareTensorOf_quotientPerfect P dual I hI,
    poincareTensorOf_quotientHodgeCompatible P dual I hI,
    poincareTensorOf_polarizationSwap dual I hI,
    poincareTensorOf_dualEndomorphismCompatible dual I hI,
    poincareTensorOf_markingCompatible dual I hI⟩

end Langlands.AbelianScheme.PolarizedFiniteLevel
