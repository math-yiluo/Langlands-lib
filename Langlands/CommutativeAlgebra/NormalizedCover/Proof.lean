import Langlands.CommutativeAlgebra.NormalizedCover
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Localization.BaseChange
import StacksFrontier.RingTheory.IntegralClosure.Pi

/-! # Normalization of a finite free generically étale algebra over a DVR -/

set_option autoImplicit false
noncomputable section

universe u

open scoped TensorProduct nonZeroDivisors

namespace Langlands.CommutativeAlgebra.NormalizedCover

/-- The integral closure in a finite étale algebra is finite even when the
algebra has several field factors. -/
private theorem finite_integralClosure (R F D : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing D] [Algebra R D] [Algebra F D] [IsScalarTower R F D]
    [Algebra.Etale F D] : Module.Finite R (integralClosure R D) := by
  obtain ⟨I, hI, L, hL, hFL, e, h⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod F D).mp inferInstance
  let : ∀ i, Algebra R (L i) := fun i => Algebra.compHom (L i) (algebraMap R F)
  have : ∀ i, IsScalarTower R F (L i) := fun i => .of_algebraMap_eq fun _ => rfl
  have : ∀ i, Module.Finite R (integralClosure R (L i)) := fun i => by
    obtain ⟨hfin, hsep⟩ := h i
    exact IsIntegralClosure.finite R F (L i) _
  let e' := (e.restrictScalars R).mapIntegralClosure.trans (integralClosurePiEquiv R L)
  exact Module.Finite.equiv e'.symm.toLinearEquiv

/-- Inverting the nonzero scalars already inverts every regular element of `C`. -/
private theorem total_fractions (R F C : Type u) [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [CommRing C] [Algebra R C]
    [Module.Finite R C] [Module.Free R C] :
    letI : Algebra C (F ⊗[R] C) := Algebra.TensorProduct.rightAlgebra
    IsFractionRing C (F ⊗[R] C) := by
  let : Algebra C (F ⊗[R] C) := Algebra.TensorProduct.rightAlgebra
  have : IsArtinianRing (F ⊗[R] C) := isArtinian_of_tower F inferInstance
  refine IsLocalization.of_le (Algebra.algebraMapSubmonoid C R⁰) C⁰ ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_iff_left.mpr fun x hx => ?_
    rw [← Algebra.smul_def] at hx
    exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hr)).mp hx
  · intro c hc
    exact IsArtinianRing.isUnit_of_mem_nonZeroDivisors
      (IsLocalization.nonZeroDivisors_le_comap (Algebra.algebraMapSubmonoid C R⁰) (F ⊗[R] C) hc)

/-- The generic comparison is injective by clearing denominators and
surjective by the section induced by `pullback`. -/
private theorem generic_bijective (R F C : Type u) [CommRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] [CommRing C] [Algebra R C]
    [Module.Finite R C] : Function.Bijective (generic R F C) := by
  constructor
  · refine IsLocalizedModule.injective_of_map_eq R⁰ (TensorProduct.mk R F (algebra R F C) 1)
      (g := ((generic R F C).restrictScalars R).toLinearMap) ?_
    intro x y h
    change generic R F C (1 ⊗ₜ[R] x) = generic R F C (1 ⊗ₜ[R] y) at h
    have hxy : x = y := by simpa [generic, ← Algebra.TensorProduct.one_def] using h
    rw [hxy]
  · intro z
    exact ⟨Algebra.TensorProduct.lTensor (S := F) F (pullback R F C) z,
      DFunLike.congr_fun (generic_pullback R F C) z⟩

/-- The normalization is finite free of the original rank and preserves the generic fibre. -/
theorem normalization : NormalizationStatement.{u} := by
  intro R F C _ _ _ _ _ _ _ _ _ _ _
  let : Algebra C (F ⊗[R] C) := Algebra.TensorProduct.rightAlgebra
  have : IsFractionRing C (F ⊗[R] C) := total_fractions R F C
  have hg := generic_bijective R F C
  have : Module.Finite R (algebra R F C) := finite_integralClosure R F (F ⊗[R] C)
  have : Module.IsTorsionFree R (F ⊗[R] C) := .trans_faithfulSMul R F _
  have : Module.IsTorsionFree R (algebra R F C) := IsIntegralClosure.isTorsionFree R (F ⊗[R] C)
  have : Module.Free R (algebra R F C) := inferInstance
  refine ⟨inferInstance, IsIntegralClosure.tower_top (R := R), ?_, hg, inferInstance,
    inferInstance, ?_⟩
  · intro x y h
    exact IsFractionRing.injective C (F ⊗[R] C) (congrArg Subtype.val h)
  · have he := (AlgEquiv.ofBijective (generic R F C) hg).toLinearEquiv.finrank_eq
    rwa [Module.finrank_baseChange, Module.finrank_baseChange] at he

end Langlands.CommutativeAlgebra.NormalizedCover
