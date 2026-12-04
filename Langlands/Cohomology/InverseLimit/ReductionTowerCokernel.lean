import Langlands.Cohomology.DivisibleSystem.Reduction
import Langlands.Cohomology.DivisibleSystem.ReductionAdic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Recognition of a reduction tower degree by degree -/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Cohomology.DivisibleSystem

section Modules

variable {R : Type u} [CommRing R] (ℓ m : ℕ) {M N L : ModuleCat.{u} R}

/-- A module map identified by linear equivalences with the quotient projection has the
surjectivity, annihilation and kernel properties of that projection. -/
theorem moduleReductionProjection_properties (p : M →ₗ[R] N)
    (e : M ≃ₗ[R] L) (f : N ≃ₗ[R] L ⧸ (Ideal.span {(ℓ : R)} ^ m • ⊤ : Submodule R L))
    (h : ∀ x, f (p x) = Submodule.Quotient.mk (e x)) :
    Function.Surjective p ∧ (∀ x, p ((ℓ : R) ^ m • x) = 0) ∧
      ∀ x, p x = 0 → ∃ y, (ℓ : R) ^ m • y = x := by
  let J : Submodule R L := Ideal.span {(ℓ : R)} ^ m • ⊤
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := J.mkQ_surjective (f y)
    refine ⟨e.symm z, f.injective ?_⟩
    rw [h, e.apply_symm_apply]
    exact hz
  · intro x
    apply f.injective
    rw [h, map_smul, map_zero, Submodule.Quotient.mk_eq_zero, ← range_powSMul]
    exact ⟨e x, powSMul_moduleCat_hom_apply ℓ L m (e x)⟩
  · intro x hx
    have he : (Submodule.Quotient.mk (e x) : L ⧸ J) = 0 := by
      rw [← h, hx, map_zero]
    have hm := (Submodule.Quotient.mk_eq_zero J).mp he
    obtain ⟨z, hz⟩ := (show e x ∈ LinearMap.range (powSMul ℓ m L).hom by
      rw [range_powSMul]
      exact hm)
    refine ⟨e.symm z, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact (powSMul_moduleCat_hom_apply ℓ L m z).symm.trans hz

end Modules

variable {R : Type u} [CommRing R] {I : Type u} {c : ComplexShape I}
  (K : HomologicalComplex (ModuleCat.{u} R) c) (ℓ : ℕ)
  (T : ℕᵒᵖ ⥤ HomologicalComplex (ModuleCat.{u} R) c)
  (π : (Functor.const ℕᵒᵖ).obj K ⟶ T)
  (hzero : ∀ i, powSMul ℓ i.unop K ≫ π.app i = 0)

/-- The projections form the cokernel of scalar multiplication when their degreewise
kernels are the scalar multiples and their degreewise maps are surjective. -/
def isCokernel_of_degreewise_projection
    (hs : ∀ (i : ℕᵒᵖ) j, Function.Surjective ((π.app i).f j))
    (he : ∀ (i : ℕᵒᵖ) j (x : K.X j), (π.app i).f j x = 0 →
      ∃ y : K.X j, (ℓ : R) ^ i.unop • y = x) (i : ℕᵒᵖ) :
    IsColimit (CokernelCofork.ofπ (π.app i) (hzero i)) := by
  let S := ShortComplex.mk (powSMul ℓ i.unop K) (π.app i) (hzero i)
  have : Epi S.g := HomologicalComplex.epi_of_epi_f _
    (fun j => (ModuleCat.epi_iff_surjective _).mpr (hs i j))
  have hS : S.Exact := by
    apply HomologicalComplex.exact_of_degreewise_exact
    intro j
    refine (ShortComplex.moduleCat_exact_iff _).2 ?_
    intro x hx
    obtain ⟨y, hy⟩ := he i j x hx
    refine ⟨y, ?_⟩
    have hf : (powSMul ℓ i.unop K).f j = powSMul ℓ i.unop (K.X j) := by
      simp only [powSMul, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]
    change ((powSMul ℓ i.unop K).f j).hom y = x
    rw [hf, powSMul_moduleCat_hom_apply]
    exact hy
  exact hS.gIsCokernel

variable (hπ : ∀ i, IsColimit (CokernelCofork.ofπ (π.app i) (hzero i)))

private def reductionTowerProjectionIsoApp (i : ℕᵒᵖ) :
    (reductionTower ℓ K).obj i ≅ T.obj i :=
  (reductionπIsCokernel ℓ K i.unop).coconePointUniqueUpToIso (hπ i)

include hπ in
private theorem reductionπ_comp_projectionIsoApp (i : ℕᵒᵖ) :
    reductionπ ℓ K i.unop ≫ (reductionTowerProjectionIsoApp K ℓ T π hzero hπ i).hom = π.app i :=
  (reductionπIsCokernel ℓ K i.unop).comp_coconePointUniqueUpToIso_hom (hπ i)
    WalkingParallelPair.one

/-- The natural comparison with the actual reduction tower, when the compatible
projections exhibit its cokernels. -/
def reductionTowerProjectionIso : reductionTower ℓ K ≅ T :=
  NatIso.ofComponents (reductionTowerProjectionIsoApp K ℓ T π hzero hπ) (by
    intro i j f
    apply (cancel_epi (reductionπ ℓ K i.unop)).1
    rw [← Category.assoc, reductionπ_map, reductionπ_comp_projectionIsoApp,
      ← Category.assoc, reductionπ_comp_projectionIsoApp]
    have hn : 𝟙 K ≫ π.app j = π.app i ≫ T.map f := π.naturality f
    rwa [Category.id_comp] at hn)

/-- The tower isomorphism commutes with the originally given projections. -/
@[reassoc] theorem reductionπ_comp_projectionIso (i : ℕᵒᵖ) :
    reductionπ ℓ K i.unop ≫ (reductionTowerProjectionIso K ℓ T π hzero hπ).hom.app i = π.app i :=
  reductionπ_comp_projectionIsoApp K ℓ T π hzero hπ i

end Langlands.Cohomology.DivisibleSystem
