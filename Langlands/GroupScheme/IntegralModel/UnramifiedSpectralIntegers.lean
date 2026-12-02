import Langlands.GroupScheme.IntegralModel.UnramifiedTorusFiniteSplitting
import Langlands.Galois.Local.SeparableUnramifiedFiniteArithmetic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # Spectral integers of a finite unramified extension: uniformizer and Galois action -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open scoped ValuativeRel
open IsLocalRing

namespace Langlands.GroupScheme.IntegralModel.UnramifiedTorusSplitting

open Langlands.LocalGalois Langlands.LocalGalois.Separable

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance unramifiedSpectralNormedField : NontriviallyNormedField F :=
  localNormedField F
local instance unramifiedSpectralUltrametric : IsUltrametricDist F :=
  localNormedField_ultrametric F
local instance unramifiedSpectralComplete : CompleteSpace F :=
  localNormedField_complete F

local instance unramifiedSpectralHasExtension (L : Type u) [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] :
    (ValuativeRel.valuation F).HasExtension (spectralValuation F L) :=
  spectralValuation_hasExtension F L

local instance unramifiedSpectralIntegerAlgebra (L : Type u) [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] : Algebra ↥𝒪[F] (extensionIntegers F L) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := spectralValuation F L)

variable (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E]

/-- The spectral integers of a finite arithmetically unramified intermediate field form a
discrete valuation ring, and a uniformizer of the base integers stays a uniformizer. -/
theorem exists_uniformizer_of_arithmeticUnramified (hunr : ArithmeticUnramified F E) :
    IsDiscreteValuationRing (extensionIntegers F E) ∧
      ∃ ϖ : extensionIntegers F E, Irreducible ϖ ∧
        ∃ c : F, ((ϖ : E)) = algebraMap F E c := by
  let A := extensionIntegers F E
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible (baseIntegers F)
  let ϖ : A := algebraMap (baseIntegers F) A ϖ₀
  have hinj : Function.Injective (algebraMap (baseIntegers F) A) :=
    Valuation.HasExtension.algebraMap_injective
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    apply hϖ₀.ne_zero
    apply hinj
    rw [map_zero]
    exact h
  have hmax : maximalIdeal A = Ideal.span {ϖ} := by
    rw [← hunr.1, hϖ₀.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hnf : ¬ IsField A := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact hϖ0
  have : Algebra.IsSeparable F E := inferInstance
  have : IsNoetherianRing A := IsNoetherianRing.of_finite (baseIntegers F) A
  have hprin : (maximalIdeal A).IsPrincipal := ⟨⟨ϖ, hmax⟩⟩
  have hdvr : IsDiscreteValuationRing A :=
    ((IsDiscreteValuationRing.TFAE A hnf).out 1 5).mpr hprin
  exact ⟨hdvr, ϖ, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal ϖ hϖ0 hmax, (ϖ₀ : F), rfl⟩

/-- An automorphism of `E` over `F` restricts to an `𝒪[F]`-algebra automorphism of the
spectral integers. -/
def integerGaloisEquiv (σ : E ≃ₐ[F] E) :
    extensionIntegers F E ≃ₐ[↥𝒪[F]] extensionIntegers F E where
  toFun x := ⟨σ x, by
    change spectralNorm F E (σ x) ≤ 1
    exact (spectralNorm_eq_of_equiv (K := F) σ (x : E)).symm.le.trans x.property⟩
  invFun x := ⟨σ.symm x, by
    change spectralNorm F E (σ.symm x) ≤ 1
    exact (spectralNorm_eq_of_equiv (K := F) σ.symm (x : E)).symm.le.trans x.property⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (σ.map_mul x y)
  map_add' x y := Subtype.ext (σ.map_add x y)
  commutes' r := Subtype.ext (σ.commutes (r : F))

omit [FiniteDimensional F E] in
@[simp] theorem integerGaloisEquiv_coe (σ : E ≃ₐ[F] E) (x : extensionIntegers F E) :
    ((integerGaloisEquiv F E σ x : extensionIntegers F E) : E) = σ x := rfl

omit [FiniteDimensional F E] in
/-- The restricted automorphism is compatible with `σ` on the generic fibre. -/
theorem algebraMap_comp_integerGaloisEquiv (σ : E ≃ₐ[F] E) :
    (algebraMap (extensionIntegers F E) E).comp (integerGaloisEquiv F E σ).toRingHom =
      σ.toRingHom.comp (algebraMap (extensionIntegers F E) E) :=
  RingHom.ext fun _ => rfl

end Langlands.GroupScheme.IntegralModel.UnramifiedTorusSplitting
