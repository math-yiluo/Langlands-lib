import Langlands.AbelianVariety.FiniteField.EndomorphismCharacteristicPolynomial
import Langlands.AbelianVariety.FiniteField.FrobeniusAlgebra
import Langlands.AbelianVariety.FiniteField.FrobeniusTateAction
import Langlands.AbelianVariety.FiniteField.IntertwinerDimension
import Langlands.AbelianVariety.TateModuleBridge
import Langlands.AbelianScheme.StructureCohomologyVanishing
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Intertwiners of the rational Frobenius actions -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Module Polynomial
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] [Finite k]
variable (A B : AbelianScheme (Spec (.of k)))

/-- The scheme Frobenius acting on the integral Tate module. -/
abbrev integralTateFrobenius (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.End ℤ_[ℓ] (Tate.PrimeAdic.Integral A (Scheme.specAlgebraicClosure k) ℓ) :=
  Tate.PrimeAdic.map (Scheme.specAlgebraicClosure k) ℓ (fieldFrobenius A).asHom

/-- The scheme Frobenius acting on the rational Tate module. -/
abbrev rationalTateFrobenius (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.End ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ) :=
  Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure k) ℓ (fieldFrobenius A).asHom

/-- Linear maps between rational Tate modules that commute with scheme Frobenius. -/
abbrev rationalTateHomFrobenius (ℓ : ℕ) [Fact ℓ.Prime] :=
  AbelianVariety.linearIntertwiners (rationalTateFrobenius A ℓ) (rationalTateFrobenius B ℓ)

/-- The minimal polynomial of Frobenius in its commutative rational algebra. -/
def frobeniusMinimalPolynomial : ℚ[X] :=
  minpoly ℚ (frobeniusAlgebraGenerator A)

theorem frobeniusMinimalPolynomial_separable [Module.Finite ℚ (End0 A)] :
    (frobeniusMinimalPolynomial A).Separable := by
  let x := frobeniusAlgebraGenerator A
  have hx : IsIntegral ℚ x :=
    (isIntegral_algHom_iff (frobeniusAlgebraInclusion A)
      (frobeniusAlgebraInclusion_injective A)).mp (IsIntegral.of_finite ℚ _)
  apply PerfectField.separable_iff_squarefree.mpr
  apply IsRadical.squarefree (minpoly.ne_zero hx)
  intro n p hp
  apply minpoly.dvd ℚ x
  obtain ⟨q, hq⟩ := hp
  have hn : (aeval x p) ^ n = 0 := by
    rw [← map_pow, hq, map_mul, minpoly.aeval ℚ x, zero_mul]
  exact IsNilpotent.eq_zero ⟨n, hn⟩

theorem aeval_rationalTateFrobenius_frobeniusMinimalPolynomial (ℓ : ℕ) [Fact ℓ.Prime] :
    aeval (rationalTateFrobenius A ℓ) (frobeniusMinimalPolynomial A) = 0 := by
  let ρ := (Tate.PrimeAdic.rationalEndAction (Scheme.specAlgebraicClosure k) ℓ A).comp
    (frobeniusAlgebraInclusion A)
  have hρ : ρ (frobeniusAlgebraGenerator A) = rationalTateFrobenius A ℓ :=
    rationalTateIntegralEndAction_apply ℓ (fieldFrobenius A)
  rw [← hρ, frobeniusMinimalPolynomial]
  exact minpoly.aeval_algHom ℚ ρ (frobeniusAlgebraGenerator A)

theorem rationalTateFrobenius_isSemisimple [Module.Finite ℚ (End0 A)]
    (ℓ : ℕ) [Fact ℓ.Prime] : Module.End.IsSemisimple (rationalTateFrobenius A ℓ) := by
  refine End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (frobeniusMinimalPolynomial A).map (algebraMap ℚ ℚ_[ℓ]))
    (frobeniusMinimalPolynomial_separable A).map.squarefree ?_
  rw [← Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ ℚ_[ℓ] _).symm]
  exact aeval_rationalTateFrobenius_frobeniusMinimalPolynomial A ℓ

/-- The dimension of rational Frobenius intertwiners is independent of the invertible prime. -/
theorem finrank_rationalTateHomFrobenius_eq
    [Module.Finite ℚ (End0 A)] [Module.Finite ℚ (End0 B)]
    (ℓ m : ℕ) [Fact ℓ.Prime] [Fact m.Prime] (hℓ : (ℓ : k) ≠ 0) (hm : (m : k) ≠ 0) :
    finrank ℚ_[ℓ] (rationalTateHomFrobenius A B ℓ) =
      finrank ℚ_[m] (rationalTateHomFrobenius A B m) := by
  obtain ⟨gA, hgA⟩ := exists_hasRelativeDimension_of_field A
  obtain ⟨gB, hgB⟩ := exists_hasRelativeDimension_of_field B
  obtain ⟨p, -, hp⟩ := exists_rationalEndomorphismCharacteristicPolynomial hgA (fieldFrobenius A)
  obtain ⟨q, -, hq⟩ := exists_rationalEndomorphismCharacteristicPolynomial hgB (fieldFrobenius B)
  let := rationalTateAtClosure_finite hgA hℓ
  let := rationalTateAtClosure_finite hgB hℓ
  let := rationalTateAtClosure_finite hgA hm
  let := rationalTateAtClosure_finite hgB hm
  exact AbelianVariety.finrank_linearIntertwiners_eq_of_charpoly
    (rationalTateFrobenius A ℓ) (rationalTateFrobenius B ℓ)
    (rationalTateFrobenius A m) (rationalTateFrobenius B m)
    (rationalTateFrobenius_isSemisimple A ℓ) (rationalTateFrobenius_isSemisimple B ℓ)
    (rationalTateFrobenius_isSemisimple A m) (rationalTateFrobenius_isSemisimple B m)
    p q (hp ℓ hℓ).symm (hq ℓ hℓ).symm (hp m hm).symm (hq m hm).symm

omit [Finite k] in
/-- The integral Tate module is finite free at an invertible prime. -/
theorem integralTateAtClosure_free_finite (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    Free ℤ_[ℓ] (Tate.PrimeAdic.Integral A (Scheme.specAlgebraicClosure k) ℓ) ∧
      Module.Finite ℤ_[ℓ] (Tate.PrimeAdic.Integral A (Scheme.specAlgebraicClosure k) ℓ) := by
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field A
  have hu : IsUnit (ℓ : Γ(Spec (.of k), ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let b : (Fin (2 * g) → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]]
      Tate.PrimeAdic.Integral A (Scheme.specAlgebraicClosure k) ℓ :=
    (Tate.PrimeAdic.geometricPrimeAdicRank _ A g hg ℓ hu
      (AlgebraicClosure k) (Scheme.specAlgebraicClosure k).hom).1.some
  exact ⟨Module.Free.of_equiv b, Module.Finite.equiv b⟩

end Langlands.AbelianScheme

namespace Langlands.AbelianVariety

open AbelianScheme IsAbelianVariety

variable {k : Type u} [Field k] [Finite k]
variable (A B : Over (Spec (.of k)))
variable [GrpObj A] [GrpObj B] [IsAbelianVariety A] [IsAbelianVariety B]
variable (ℓ : ℕ) [Fact ℓ.Prime]

private theorem tateModuleEquiv_integralTateFrobenius
    (x : Tate.PrimeAdic.Integral (toAbelianScheme A) (Scheme.specAlgebraicClosure k) ℓ) :
    tateModuleEquiv A ℓ (integralTateFrobenius (toAbelianScheme A) ℓ x) =
      tateModuleMap (ℓ := ℓ) (frobenius A).overHom (tateModuleEquiv A ℓ x) :=
  tateModuleEquiv_map ℓ (frobenius A) x

set_option backward.isDefEq.respectTransparency false in
/-- The integral Galois-equivariant Hom space identifies with the integral scheme
Frobenius intertwiners in the Library's Tate modules. -/
def tateHomGalEquivLinearIntertwiners :
    tateModuleHomGal ℓ A B ≃ₗ[ℤ_[ℓ]]
      linearIntertwiners (integralTateFrobenius (toAbelianScheme A) ℓ)
        (integralTateFrobenius (toAbelianScheme B) ℓ) := by
  let eA := tateModuleEquiv A ℓ
  let eB := tateModuleEquiv B ℓ
  let e : (tateModule ℓ A →ₗ[ℤ_[ℓ]] tateModule ℓ B) ≃ₗ[ℤ_[ℓ]]
      (Tate.PrimeAdic.Integral (toAbelianScheme A) (Scheme.specAlgebraicClosure k) ℓ →ₗ[ℤ_[ℓ]]
        Tate.PrimeAdic.Integral (toAbelianScheme B) (Scheme.specAlgebraicClosure k) ℓ) :=
    LinearEquiv.arrowCongr eA.symm eB.symm
  refine e.ofSubmodules _ _ ?_
  rw [← tateModuleHomFrobenius_eq_tateModuleHomGal]
  ext f
  rw [Submodule.mem_map_equiv, mem_linearIntertwiners_iff]
  change (∀ t, eB (f (eA.symm (tateModuleMap (frobenius A).overHom t))) =
      tateModuleMap (frobenius B).overHom (eB (f (eA.symm t)))) ↔ _
  constructor
  · intro h x
    have hx := h (eA x)
    rw [← tateModuleEquiv_integralTateFrobenius A ℓ, eA.symm_apply_apply, eA.symm_apply_apply,
      ← tateModuleEquiv_integralTateFrobenius B ℓ] at hx
    exact eB.injective hx
  · intro h t
    obtain ⟨x, rfl⟩ := eA.surjective t
    rw [← tateModuleEquiv_integralTateFrobenius A ℓ, eA.symm_apply_apply, eA.symm_apply_apply,
      ← tateModuleEquiv_integralTateFrobenius B ℓ, h]

/-- On integral Tate vectors, the intertwiner comparison is conjugation by
the geometric Tate-module equivalences. -/
theorem tateHomGalEquivLinearIntertwiners_apply (f : tateModuleHomGal ℓ A B)
    (x : Tate.PrimeAdic.Integral (toAbelianScheme A) (Scheme.specAlgebraicClosure k) ℓ) :
    (tateHomGalEquivLinearIntertwiners A B ℓ f).1 x =
      (tateModuleEquiv B ℓ).symm (f.1 (tateModuleEquiv A ℓ x)) := rfl

/-- Extending scalars on integral Galois-equivariant maps gives the rational
Frobenius intertwiners. -/
def extendTateHomGal (hℓ : (ℓ : k) ≠ 0) :
    ℚ_[ℓ] ⊗[ℤ_[ℓ]] tateModuleHomGal ℓ A B ≃ₗ[ℚ_[ℓ]]
      rationalTateHomFrobenius (toAbelianScheme A) (toAbelianScheme B) ℓ := by
  letI := (integralTateAtClosure_free_finite (toAbelianScheme A) ℓ hℓ).1
  letI := (integralTateAtClosure_free_finite (toAbelianScheme B) ℓ hℓ).1
  letI := (integralTateAtClosure_free_finite (toAbelianScheme A) ℓ hℓ).2
  letI := (integralTateAtClosure_free_finite (toAbelianScheme B) ℓ hℓ).2
  exact ((tateHomGalEquivLinearIntertwiners A B ℓ).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).trans
    (extendLinearIntertwiners ℚ_[ℓ] _ _)

/-- On pure tensors, the comparison extends the transported integral map linearly. -/
theorem extendTateHomGal_tmul (hℓ : (ℓ : k) ≠ 0)
    (c : ℚ_[ℓ]) (f : tateModuleHomGal ℓ A B) :
    (extendTateHomGal A B ℓ hℓ (c ⊗ₜ[ℤ_[ℓ]] f)).1 =
      c • ((tateHomGalEquivLinearIntertwiners A B ℓ f).1.baseChange ℚ_[ℓ]) := by
  let := (integralTateAtClosure_free_finite (toAbelianScheme A) ℓ hℓ).1
  let := (integralTateAtClosure_free_finite (toAbelianScheme B) ℓ hℓ).1
  let := (integralTateAtClosure_free_finite (toAbelianScheme A) ℓ hℓ).2
  let := (integralTateAtClosure_free_finite (toAbelianScheme B) ℓ hℓ).2
  exact extendLinearMapsEquiv_tmul ℚ_[ℓ] c ((tateHomGalEquivLinearIntertwiners A B ℓ f).1)

omit [Finite k] in
/-- The Galois-equivariant maps form a finite free module at an invertible prime. -/
theorem tateModuleHomGal_free_finite (hℓ : (ℓ : k) ≠ 0) :
    Module.Free ℤ_[ℓ] (tateModuleHomGal ℓ A B) ∧
      Module.Finite ℤ_[ℓ] (tateModuleHomGal ℓ A B) := by
  let hA := integralTateAtClosure_free_finite (toAbelianScheme A) ℓ hℓ
  let hB := integralTateAtClosure_free_finite (toAbelianScheme B) ℓ hℓ
  let := hA.1
  let := hB.1
  let := hA.2
  let := hB.2
  let : Module.Free ℤ_[ℓ] (tateModule ℓ A) := Module.Free.of_equiv (tateModuleEquiv A ℓ)
  let : Module.Free ℤ_[ℓ] (tateModule ℓ B) := Module.Free.of_equiv (tateModuleEquiv B ℓ)
  let : Module.Finite ℤ_[ℓ] (tateModule ℓ A) := Module.Finite.equiv (tateModuleEquiv A ℓ)
  let : Module.Finite ℤ_[ℓ] (tateModule ℓ B) := Module.Finite.equiv (tateModuleEquiv B ℓ)
  let b := (Module.Free.chooseBasis ℤ_[ℓ] (tateModule ℓ A)).linearMap
    (Module.Free.chooseBasis ℤ_[ℓ] (tateModule ℓ B))
  exact ⟨Module.Free.of_basis (Submodule.basisOfPid b (tateModuleHomGal ℓ A B)).2,
    inferInstance⟩

/-- The integral Galois-equivariant Hom module has the rank of the rational
Frobenius intertwiners. -/
theorem finrank_tateModuleHomGal_eq_finrank_rationalTateHomFrobenius (hℓ : (ℓ : k) ≠ 0) :
    finrank ℤ_[ℓ] (tateModuleHomGal ℓ A B) =
      finrank ℚ_[ℓ] (rationalTateHomFrobenius (toAbelianScheme A) (toAbelianScheme B) ℓ) := by
  let := (tateModuleHomGal_free_finite A B ℓ hℓ).1
  rw [← (extendTateHomGal A B ℓ hℓ).finrank_eq, Module.finrank_baseChange]

/-- The project statement's Galois-equivariant target has the same rank at all
invertible primes. -/
theorem finrank_tateModuleHomGal_eq
    [Module.Finite ℚ (AbelianScheme.End0 (toAbelianScheme A))]
    [Module.Finite ℚ (AbelianScheme.End0 (toAbelianScheme B))]
    (m : ℕ) [Fact m.Prime] (hℓ : (ℓ : k) ≠ 0) (hm : (m : k) ≠ 0) :
    finrank ℤ_[ℓ] (tateModuleHomGal ℓ A B) = finrank ℤ_[m] (tateModuleHomGal m A B) := by
  rw [finrank_tateModuleHomGal_eq_finrank_rationalTateHomFrobenius A B ℓ hℓ,
    finrank_tateModuleHomGal_eq_finrank_rationalTateHomFrobenius A B m hm]
  exact finrank_rationalTateHomFrobenius_eq (toAbelianScheme A) (toAbelianScheme B) ℓ m hℓ hm

end Langlands.AbelianVariety

#print axioms Langlands.AbelianScheme.frobeniusMinimalPolynomial_separable
#print axioms Langlands.AbelianScheme.aeval_rationalTateFrobenius_frobeniusMinimalPolynomial
#print axioms Langlands.AbelianScheme.rationalTateFrobenius_isSemisimple
#print axioms Langlands.AbelianScheme.finrank_rationalTateHomFrobenius_eq
#print axioms Langlands.AbelianScheme.integralTateAtClosure_free_finite
#print axioms Langlands.AbelianVariety.tateModuleEquiv_integralTateFrobenius
#print axioms Langlands.AbelianVariety.tateHomGalEquivLinearIntertwiners_apply
#print axioms Langlands.AbelianVariety.extendTateHomGal_tmul
#print axioms Langlands.AbelianVariety.tateModuleHomGal_free_finite
#print axioms Langlands.AbelianVariety.finrank_tateModuleHomGal_eq_finrank_rationalTateHomFrobenius
#print axioms Langlands.AbelianVariety.finrank_tateModuleHomGal_eq
