import Langlands.Representation.RealReductive.UnitaryLieOrbitalGerms

/-!
# Characteristic-coefficient radial operators on orbital germs

Vieta's formula makes each Cartan characteristic coefficient homogeneous.
Commuting its multiplication operator with the angle Laplacian once per
factor yields the associated constant-coefficient operator. Quadratic and
multiplication intertwining transfer the commutator to ambient tests.
-/

open Function Langlands.Analysis MeasureTheory MeasureTheory.Measure
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator Nat

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤

/-- The iterated commutator of the trace Laplacian with multiplication
by an ambient characteristic coefficient, acting on tests. -/
def unitaryLieCharpolyCommutatorTest (p : ι → ℕ) (i : ι) (k : ℕ) : ℕ → Tests → Tests
  | 0, F => unitaryLieCharpolyMultiplierTest i k F
  | j + 1, F => Sub.sub (α := Tests)
      (unitaryLieTraceLaplacianTest p (unitaryLieCharpolyCommutatorTest p i k j F))
      (unitaryLieCharpolyCommutatorTest p i k j (unitaryLieTraceLaplacianTest p F))

private theorem commutator_unitaryWeightedLieOrbitalGerm
    (μ : Measure G) [IsHaarMeasure μ] {θ : Angles} (hθ : ∀ i, Injective fun a => θ (i, a))
    (i : ι) (k j : ℕ) (F : Tests) :
    ((associativeCommutator (R := ℂ) (coordinateGermLaplacian θ) ^ j)
      (coordinateGermMultiplication θ (unitaryCartanCoeffSymbol i k)))
      (unitaryWeightedLieOrbitalGerm μ θ hθ F) =
      unitaryWeightedLieOrbitalGerm μ θ hθ (unitaryLieCharpolyCommutatorTest p i k j F) := by
  induction j generalizing F with
  | zero =>
    simpa only [pow_zero, Module.End.one_apply, unitaryLieCharpolyCommutatorTest] using
      coordinateGermMultiplication_unitaryWeightedLieOrbitalGerm μ hθ i k F
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, associativeCommutator_apply,
      LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      coordinateGermLaplacian_unitaryWeightedLieOrbitalGerm μ hθ F, ih F,
      coordinateGermLaplacian_unitaryWeightedLieOrbitalGerm,
      ih (unitaryLieTraceLaplacianTest p F)]
    exact (map_sub (unitaryWeightedLieOrbitalGerm μ θ hθ) _ _).symm

omit [Fintype ι] in
private theorem cartanCoeffSymbol_expansion (i : ι) (k : ℕ) (hk : k ≤ n) :
    unitaryCartanCoeffSymbol (n := n) i k =
      (-1 : ℂ) ^ (n - k) • ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
        ∏ a ∈ S, MvPolynomial.X (i, a) := by
  rw [unitaryCartanCoeffSymbol, unitaryBlockCartanCharpoly_coeff_eq_powerset i k hk]
  simp only [_root_.map_sum, map_prod, map_neg, MvPolynomial.rename_X, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hS).2, Algebra.smul_def, map_pow, map_neg,
    map_one]

private theorem commutator_cartanCoeffSymbol (θ : Angles) (i : ι) (k : ℕ) (hk : k ≤ n) :
    (associativeCommutator (R := ℂ) (coordinateGermLaplacian θ) ^ (n - k))
      (coordinateGermMultiplication θ (unitaryCartanCoeffSymbol i k)) =
      (((n - k)! : ℂ) * 2 ^ (n - k)) • coordinateGermDifferential θ (unitaryCartanCoeffSymbol i k) := by
  rw [cartanCoeffSymbol_expansion i k hk, map_smul, map_smul, map_smul, smul_comm]
  congr 1
  simp only [_root_.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h := coordinateGermLaplacian_commutator_prod_X θ (S.toList.map fun a => (i, a))
  simpa only [List.length_map, Finset.length_toList, (Finset.mem_powersetCard.mp hS).2,
    List.map_map, Finset.prod_map_toList, Function.comp_apply] using h

omit [Fintype ι] in
private theorem cartanCoeffSymbol_eq_zero (i : ι) (k : ℕ) (hk : n < k) :
    unitaryCartanCoeffSymbol (n := n) i k = 0 := by
  rw [unitaryCartanCoeffSymbol, Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
  simpa only [unitaryBlockCartanCharpoly, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
    Finset.card_univ, Fintype.card_fin] using hk

/-- The characteristic-coefficient differential operator on weighted orbital
    germs is induced by a single operator on ambient tests. -/
theorem exists_unitaryLieCartanCoeff_radialTest (p : ι → ℕ) (i : ι) (k : ℕ) :
    ∃ T : Tests → Tests, ∀ (μ : Measure (productUnitaryGroup ι n p)) [IsHaarMeasure μ] (θ : Angles)
      (hθ : ∀ i, Injective fun a => θ (i, a)) (F : Tests),
      unitaryWeightedLieOrbitalGerm μ θ hθ (T F) =
        coordinateGermDifferential θ (unitaryCartanCoeffSymbol i k)
          (unitaryWeightedLieOrbitalGerm μ θ hθ F) := by
  by_cases hk : k ≤ n
  · let c : ℂ := ((n - k)! : ℂ) * 2 ^ (n - k)
    have hc : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (by norm_num))
    refine ⟨fun F => c⁻¹ • unitaryLieCharpolyCommutatorTest p i k (n - k) F, ?_⟩
    intro μ _ θ hθ F
    have h := commutator_unitaryWeightedLieOrbitalGerm μ hθ i k (n - k) F
    rw [commutator_cartanCoeffSymbol θ i k hk, LinearMap.smul_apply] at h
    change c • _ = _ at h
    rw [map_smul, ← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · refine ⟨fun _ => 0, ?_⟩
    intro μ _ θ hθ F
    rw [cartanCoeffSymbol_eq_zero i k (Nat.lt_of_not_ge hk), map_zero, map_zero, LinearMap.zero_apply]

/-- Every symbol in the block characteristic-coefficient algebra acts on
weighted orbital germs through an operator on ambient tests. The operator
is independent of the regular angle and of the Haar measure. -/
theorem exists_unitaryLieCartan_radialTest (p : ι → ℕ)
    {P : MvPolynomial (Σ _ : ι, Fin n) ℂ}
    (hP : P ∈ unitaryBlockCartanCoefficientAlgebra ℂ (fun _ : ι => n)) :
    ∃ T : Tests → Tests, ∀ (μ : Measure (productUnitaryGroup ι n p)) [IsHaarMeasure μ] (θ : Angles)
      (hθ : ∀ i, Injective fun a => θ (i, a)) (F : Tests),
      unitaryWeightedLieOrbitalGerm μ θ hθ (T F) =
        coordinateGermDifferential θ (MvPolynomial.rename (fun v => (v.1, v.2)) P)
          (unitaryWeightedLieOrbitalGerm μ θ hθ F) := by
  change P ∈ Algebra.adjoin ℂ _ at hP
  induction hP using Algebra.adjoin_induction with
  | mem P hP =>
    obtain ⟨⟨i, k⟩, rfl⟩ := hP
    exact exists_unitaryLieCartanCoeff_radialTest (n := n) p i k
  | algebraMap c =>
    refine ⟨fun F => c • F, ?_⟩
    intro μ _ θ hθ F
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul]
  | add P Q _ _ hP hQ =>
    obtain ⟨T, hT⟩ := hP
    obtain ⟨U, hU⟩ := hQ
    refine ⟨fun F => T F + U F, ?_⟩
    intro μ _ θ hθ F
    rw [map_add, map_add, map_add, LinearMap.add_apply, hT, hU]
  | mul P Q _ _ hP hQ =>
    obtain ⟨T, hT⟩ := hP
    obtain ⟨U, hU⟩ := hQ
    refine ⟨fun F => T (U F), ?_⟩
    intro μ _ θ hθ F
    rw [map_mul, map_mul, Module.End.mul_apply, hT, hU]

end

end Langlands.RealReductive
