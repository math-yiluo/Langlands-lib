import Langlands.AbelianVariety.FiniteField.RationalTateGeometricPoint
import Langlands.AbelianScheme.HomTateInjectiveProof
import Langlands.GroupScheme.Absolute.RationalPointClosureSolvable

/-! # Injectivity of the scalar-extended rational Tate map over a field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace Langlands.AbelianScheme

open Tate.PrimeAdic AbelianVariety TensorProduct.AlgebraTensorModule

variable {k : Type u} [Field k]
variable (A B : AbelianScheme (Spec (.of k))) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Injectivity of the scalar-extended rational Tate map on the Hom space
at the algebraic closure. -/
def HasInjectiveRationalTateComparison : Prop :=
  Function.Injective (extendRationalTateHomMapAt A B ℓ (Scheme.specAlgebraicClosure k))

/-- Over any field, the scalar-extended rational Tate map at the algebraic
closure is injective at primes invertible in the field. -/
theorem extendRationalTateHomMapAt_injective (hℓ : (ℓ : k) ≠ 0) :
    HasInjectiveRationalTateComparison A B ℓ := by
  let T := Scheme.specAlgebraicClosure k
  obtain ⟨FA, hA⟩ := integralTateAtClosure_free_finite A ℓ hℓ
  obtain ⟨FB, hB⟩ := integralTateAtClosure_free_finite B ℓ hℓ
  let _ : Module.Free ℤ_[ℓ] (Integral A T ℓ) := FA
  let _ : Module.Free ℤ_[ℓ] (Integral B T ℓ) := FB
  let _ : Module.Finite ℤ_[ℓ] (Integral A T ℓ) := hA
  let _ : Module.Finite ℤ_[ℓ] (Integral B T ℓ) := hB
  let _ : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  let E := extendLinearMapsEquiv (R := ℤ_[ℓ]) (V := Integral A T ℓ) (W := Integral B T ℓ) ℚ_[ℓ]
  let DQ := cancelBaseChange ℤ ℚ ℚ_[ℓ] ℚ_[ℓ] (A ⟶ B)
  let DZ := cancelBaseChange ℤ ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] (A ⟶ B)
  let F := (homTateMap A B ℓ).baseChange ℚ_[ℓ]
  let M := extendRationalTateHomMapAt A B ℓ T
  let G : ℚ_[ℓ] ⊗[ℚ] Hom0 A B →ₗ[ℚ_[ℓ]] (Rational A T ℓ →ₗ[ℚ_[ℓ]] Rational B T ℓ) :=
    E.toLinearMap.comp (F.comp (DZ.symm.toLinearMap.comp DQ.toLinearMap))
  have hM : M = G := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a z
    induction z using TensorProduct.inductionOn with
    | tmul q f =>
      change M (a ⊗ₜ[ℚ] (q ⊗ₜ[ℤ] f)) = E (F (DZ.symm (DQ (a ⊗ₜ[ℚ] (q ⊗ₜ[ℤ] f)))))
      simp only [M, F, DQ, DZ, extendRationalTateHomMapAt, LinearMap.liftBaseChange_tmul,
        rationalHomMap_tmul, cancelBaseChange_tmul, cancelBaseChange_symm_tmul,
        LinearMap.baseChange_tmul, homTateMap_tmul, one_smul]
      change a • (q • rationalMap T ℓ f) = (q • a) • rationalMap T ℓ f
      rw [← algebraMap_smul ℚ_[ℓ] q, smul_smul, Algebra.smul_def q a, mul_comm a]
    | add z w hz hw => rw [TensorProduct.tmul_add, M.map_add, G.map_add, hz, hw]
  have hF : Function.Injective F :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ]) _
      (homTateInjective k A B ℓ hℓ).1
  change Function.Injective M
  rw [hM]
  exact E.injective.comp (hF.comp (DZ.symm.injective.comp DQ.injective))

/-- Over an algebraically closed field the rational Tate map is injective
with the identity as test scheme. -/
theorem extendRationalTateHomMapAt_injective_at_identity [IsAlgClosed k]
    (hℓ : (ℓ : k) ≠ 0) :
    Function.Injective (extendRationalTateHomMapAt A B ℓ (Over.mk (𝟙 (Spec (.of k))))) := by
  let T := Scheme.specAlgebraicClosure k
  let _ : IsIso T.hom :=
    inferInstanceAs (IsIso (Langlands.GroupScheme.toAlgebraicClosure k))
  let i : T ≅ Over.mk (𝟙 (Spec (.of k))) :=
    Over.isoMk (asIso T.hom) (by change T.hom ≫ 𝟙 _ = T.hom; simp)
  exact extendRationalTateHomMapAt_injective_of_iso A B ℓ i.symm
    (extendRationalTateHomMapAt_injective A B ℓ hℓ)

end Langlands.AbelianScheme
