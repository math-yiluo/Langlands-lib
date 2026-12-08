import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Scalar cokernels of free modules and their reductions -/

noncomputable section

namespace Langlands.LinearAlgebra.ModuleScalarCokernel

open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped ChangeOfRings

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Scalar extension carries the cokernel of a scalar to the cokernel of
its image in the new coefficient ring. -/
def extendScalarsIso (φ : R →+* S) (r : R) (M : ModuleCat.{u} R) :
    (extendScalars φ).obj (cokernel (r • 𝟙 M)) ≅
      cokernel (φ r • 𝟙 ((extendScalars φ).obj M)) := by
  have hr : (extendScalars φ).map (r • 𝟙 M) = φ r • 𝟙 ((extendScalars φ).obj M) := by
    apply ExtendScalars.hom_ext
    intro x
    let : Algebra R S := φ.toAlgebra
    change (1 : S) ⊗ₜ[R, φ] (r • x) = φ r • ((1 : S) ⊗ₜ[R, φ] x)
    rw [TensorProduct.tmul_smul, ExtendScalars.smul_tmul, mul_one]
    have h : r • (1 : S) = φ r := by
      change φ r * 1 = φ r
      exact mul_one _
    exact congrArg (fun y : S => y ⊗ₜ[R, φ] x) h
  exact PreservesCokernel.iso (extendScalars φ) _ ≪≫ cokernelIsoOfEq hr

/-- Reducing first by `s` and then by a divisor `r` of `s` gives reduction
by `r` on the original module. -/
def nestedCokernelIso (r s : R) (h : r ∣ s) (M : ModuleCat.{u} R) :
    cokernel (r • 𝟙 (cokernel (s • 𝟙 M))) ≅ cokernel (r • 𝟙 M) := by
  let d := cokernel.π (s • 𝟙 M)
  let p := cokernel.π (r • 𝟙 M)
  have hs {N : ModuleCat.{u} R} (f : M ⟶ N) (hf : (r • 𝟙 M) ≫ f = 0) :
      (s • 𝟙 M) ≫ f = 0 := by
    obtain ⟨t, rfl⟩ := h
    rw [mul_comm r t, mul_smul, Linear.smul_comp, hf, smul_zero]
  let q := cokernel.desc (s • 𝟙 M) p (hs p (cokernel.condition _))
  have hdq : d ≫ q = p := cokernel.π_desc _ _ _
  have hq : (r • 𝟙 (cokernel (s • 𝟙 M))) ≫ q = 0 := by
    have : Epi d := inferInstanceAs (Epi (cokernel.π (s • 𝟙 M)))
    apply (cancel_epi d).mp
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, hdq, comp_zero]
    simpa only [Linear.smul_comp, Category.id_comp] using (cokernel.condition (r • 𝟙 M))
  have : Epi q := by
    have : Epi (d ≫ q) := hdq ▸ (inferInstanceAs (Epi (cokernel.π (r • 𝟙 M))))
    exact epi_of_epi d q
  refine (cokernelIsCokernel _).coconePointUniqueUpToIso (CokernelCofork.IsColimit.ofπ' q hq ?_)
  intro N f hf
  have hdf : (r • 𝟙 M) ≫ d ≫ f = 0 := by
    simp only [Linear.smul_comp, Category.id_comp] at hf ⊢
    rw [← Linear.comp_smul, hf, comp_zero]
  refine ⟨cokernel.desc (r • 𝟙 M) (d ≫ f) hdf, ?_⟩
  have : Epi d := inferInstanceAs (Epi (cokernel.π (s • 𝟙 M)))
  apply (cancel_epi d).mp
  rw [← Category.assoc, hdq]
  exact cokernel.π_desc _ _ _

private def quotientPi {ι : Type v} (r : R) :
    (ι → R) →ₗ[R] (ι → R ⧸ Ideal.span {r}) :=
  LinearMap.pi fun i => (Ideal.Quotient.mkₐ R (Ideal.span {r})).toLinearMap.comp (LinearMap.proj i)

private theorem quotientPi_surjective {ι : Type v} (r : R) :
    Function.Surjective (quotientPi (ι := ι) r) := by
  intro y
  choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
  exact ⟨x, funext hx⟩

/-- The cokernel of a scalar on a product of copies of the ring is the
product of copies of the principal ideal quotient. -/
def piCokernelIso (ι : Type v) (r : R) :
    cokernel (r • 𝟙 (ModuleCat.of R (ι → R))) ≅ ModuleCat.of R (ι → R ⧸ Ideal.span {r}) := by
  let f := quotientPi (ι := ι) r
  have hk : LinearMap.range (r • 𝟙 (ModuleCat.of R (ι → R))).hom = LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨y i, rfl⟩)
    · intro hx
      have h (i : ι) : x i ∈ Ideal.span {r} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (LinearMap.mem_ker.mp hx) i)
      choose y hy using fun i => Ideal.mem_span_singleton.mp (h i)
      exact ⟨y, funext fun i => (hy i).symm⟩
  exact ModuleCat.cokernelIsoRangeQuotient _ ≪≫
    ((Submodule.quotEquivOfEq _ _ hk).trans
      (f.quotKerEquivOfSurjective (quotientPi_surjective r))).toModuleIso

/-- A finite basis identifies the scalar cokernel with a free module
over the quotient, considered over the original ring. -/
def basisCokernelIso {ι : Type u} [Finite ι] {M : ModuleCat.{u} R}
    (b : Module.Basis ι R M) (r : R) :
    cokernel (r • 𝟙 M) ≅ ModuleCat.of R (ι → R ⧸ Ideal.span {r}) :=
  cokernel.mapIso _ (r • 𝟙 (ModuleCat.of R (ι → R)))
    b.equivFun.toModuleIso b.equivFun.toModuleIso (by
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]) ≪≫
    piCokernelIso ι r

end Langlands.LinearAlgebra.ModuleScalarCokernel
