import Langlands.Analysis.SeveralComplex.EntireIdentity
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockParameterExistence

/-!
# Normalized presentations for irreducible admissible archimedean blocks

If the unnormalized operators `M(σ, π, ·)` have presentations, then so do the normalized
operators `N(σ, π, ·)`, for all irreducible admissible blocks of `GL_N(ℝ)` or `GL_N(ℂ)` and
every permutation `σ`. The blocks have Langlands parameters (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockParameterExistence`); at a
point whose coordinates decrease fast enough, every factor `L(1 + s_i - s_j, π_i × π̃_j)` of the
numerator of `r(σ, π, s)⁻¹` is regular, and points where also the denominator of the
unnormalized presentation is nonzero are dense near it. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Analysis.SeveralComplex Langlands.Archimedean

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- A common bound for the absolute values of the real exponents of the blocks of finitely
many parameter lists and of their contragredients. -/
def parameterExponentBound {m : ℕ} (ds : Fin m → List S.Param) : ℝ :=
  ∑ i, ((ds i).map fun x => |S.exponentRe x| + |S.exponentRe (S.dual x)|).sum

private theorem exponentTerm_nonneg {m : ℕ} (ds : Fin m → List S.Param) (i : Fin m) :
    ∀ y ∈ (ds i).map (fun x => |S.exponentRe x| + |S.exponentRe (S.dual x)|), 0 ≤ y := by
  intro y hy
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
  positivity

theorem le_parameterExponentBound {m : ℕ} (ds : Fin m → List S.Param) {i : Fin m}
    {x : S.Param} (hx : x ∈ ds i) :
    |S.exponentRe x| + |S.exponentRe (S.dual x)| ≤ parameterExponentBound ds := by
  have h₁ := List.single_le_sum (exponentTerm_nonneg ds i) _ (List.mem_map_of_mem hx)
  have h₂ : ((ds i).map fun x => |S.exponentRe x| + |S.exponentRe (S.dual x)|).sum ≤
      parameterExponentBound ds :=
    Finset.single_le_sum
      (f := fun i => ((ds i).map fun x => |S.exponentRe x| + |S.exponentRe (S.dual x)|).sum)
      (fun j _ => List.sum_nonneg (exponentTerm_nonneg ds j)) (Finset.mem_univ i)
  exact h₁.trans h₂

/-- If the pair `L`-factors of `S` are regular in the right half-plane cut out by the
exponents, the numerator of the normalizing factor does not vanish at the point
`t_i = -2 E i`, where `E` bounds the exponents. -/
theorem exists_normalizingNumerator_ne_zero
    (hL : ∀ xs ys z, (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + S.exponentRe x + S.exponentRe y) →
      (S.pairL xs ys).denominator z ≠ 0)
    {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param) :
    ∃ t, normalizingNumerator S σ ds t ≠ 0 := by
  set E := parameterExponentBound ds with hEdef
  refine ⟨fun i => ((-(2 * E * ((i : ℕ) : ℝ)) : ℝ) : ℂ), ?_⟩
  refine Finset.prod_ne_zero_iff.mpr fun ij hij => hL _ _ _ ?_
  intro x hx y hy
  obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
  have hlt : (ij.1 : ℕ) < (ij.2 : ℕ) := ((mem_permutationInversions_iff _ _ _).1 hij).1
  have hx' := le_parameterExponentBound ds hx
  have hy' := le_parameterExponentBound ds hy₀
  have hE : 0 ≤ E :=
    (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hx'
  have hre : (1 + (((-(2 * E * ((ij.1 : ℕ) : ℝ))) : ℝ) : ℂ) -
      (((-(2 * E * ((ij.2 : ℕ) : ℝ))) : ℝ) : ℂ)).re =
        1 + 2 * E * (((ij.2 : ℕ) : ℝ) - ((ij.1 : ℕ) : ℝ)) := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    ring
  rw [hre]
  have hdiff : (1 : ℝ) ≤ ((ij.2 : ℕ) : ℝ) - ((ij.1 : ℕ) : ℝ) := by
    have h : ((ij.1 : ℕ) : ℝ) + 1 ≤ ((ij.2 : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  have hmul : 2 * E ≤ 2 * E * (((ij.2 : ℕ) : ℝ) - ((ij.1 : ℕ) : ℝ)) := by
    have h2E : 0 ≤ 2 * E := by linarith
    calc 2 * E = 2 * E * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff h2E
  have h₁ := neg_abs_le (S.exponentRe x)
  have h₂ := neg_abs_le (S.exponentRe (S.dual y₀))
  have h₃ := abs_nonneg (S.exponentRe (S.dual x))
  have h₄ := abs_nonneg (S.exponentRe y₀)
  linarith

/-- Normalized presentations exist for blocks with Langlands parameters, given presentations
of the unnormalized operators, entire `ε`-factors, and pair `L`-factors regular in the right
half-plane cut out by the exponents. -/
theorem exists_normalizedPresentation_of_parameters
    (hunn : UnnormalizedPresentationExistenceFor F)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hL : ∀ xs ys z, (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + S.exponentRe x + S.exponentRe y) →
      (S.pairL xs ys).denominator z ≠ 0)
    (a : Fˣ) {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) {ds : Fin B.length → List S.Param}
    (hds : IsBlockParameters S π ds) (σ : Equiv.Perm (Fin B.length)) :
    ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation S a σ π P := by
  obtain ⟨P₀, hP₀⟩ := hunn (S.selfDualMeasure a) N B π hπ σ
  have hden : P₀.den ≠ 0 := by
    obtain ⟨t, ht⟩ := P₀.den_ne_zero
    exact fun h => ht (congrFun h t)
  have hopen : IsOpen {t | normalizingNumerator S σ ds t ≠ 0} :=
    isOpen_ne_fun (normalizingNumerator_differentiable σ ds).continuous continuous_const
  obtain ⟨t, ht, ht'⟩ := (dense_ne_zero P₀.den_differentiable hden).exists_mem_open
    hopen (exists_normalizingNumerator_ne_zero hL σ ds)
  have h : ∃ t, normalizingNumerator S σ ds t ≠ 0 ∧ P₀.IsRegularAt t := ⟨t, ht', ht⟩
  exact ⟨normalizePresentation P₀ (hε a) h,
    normalizePresentation_isNormalized hds hP₀ (hε a) h⟩

/-- For irreducible admissible blocks of `GL_N(ℝ)`, presentations of the unnormalized
operators give normalized presentations, for every permutation. -/
theorem exists_realNormalizedPresentation (hunn : UnnormalizedPresentationExistenceFor ℝ)
    (a : ℝˣ) {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (σ : Equiv.Perm (Fin B.length)) :
    ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation realParameterSystem a σ π P := by
  obtain ⟨ds, hds⟩ := exists_realBlockParameters hπ
  exact exists_normalizedPresentation_of_parameters hunn realPairEpsilon_differentiable
    (fun xs ys z h => realPairLFactorRightHalfPlaneRegularity xs ys z h) a hπ hds σ

/-- For irreducible admissible blocks of `GL_N(ℂ)`, presentations of the unnormalized
operators give normalized presentations, for every permutation. -/
theorem exists_complexNormalizedPresentation (hunn : UnnormalizedPresentationExistenceFor ℂ)
    (a : ℂˣ) {N : ℕ} {B : BlockShape N} {π : Blocks ℂ B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (σ : Equiv.Perm (Fin B.length)) :
    ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation complexParameterSystem a σ π P := by
  obtain ⟨ds, hds⟩ := exists_complexBlockParameters hπ
  exact exists_normalizedPresentation_of_parameters hunn complexPairEpsilon_differentiable
    (fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h) a hπ hds σ

end Langlands.NormalizedIntertwining.Archimedean
