import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealUnnormalizedPresentationExistence

/-!
# Archimedean normalized presentations with specified witnesses

The clauses of `IsNormalizedPresentation` with the Langlands parameters `ds` of the blocks and
the unnormalized presentation `P₀` fixed, and their existence for given parameters `ds`. See
the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Analysis.SeveralComplex

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)

/-- The clauses of `IsNormalizedPresentation S a σ π P` with specified witnesses: `ds` are
Langlands parameters of the blocks, `P₀` presents `M(σ, π, ·)` for the Haar measure self-dual
for `ψ_a`, and `P` satisfies the cleared identity
`P.num s / P.den s = (normalizingDenominator / normalizingNumerator) · P₀.num s / P₀.den s`
with these `ds`, `P₀`. -/
def IsNormalizedPresentationWith (a : Fˣ) {N : ℕ} {B : BlockShape N}
    (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B) (ds : Fin B.length → List S.Param)
    (P₀ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  IsBlockParameters S π ds ∧
    IsUnnormalizedPresentation (S.selfDualMeasure a) σ π P₀ ∧
    ∀ s : Fin B.length → ℂ,
      (normalizingNumerator S σ ds s * P₀.den s) • P.num s =
        (P.den s * normalizingDenominator S σ ds a s) • P₀.num s

variable {S}

/-- A presentation with specified witnesses is a presentation of `N(σ, π, ·)`. -/
theorem IsNormalizedPresentationWith.isNormalizedPresentation {a : Fˣ} {N : ℕ}
    {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B}
    {ds : Fin B.length → List S.Param}
    {P₀ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (h : IsNormalizedPresentationWith S a σ π ds P₀ P) :
    IsNormalizedPresentation S a σ π P :=
  ⟨ds, P₀, h⟩

/-- For irreducible admissible blocks with Langlands parameters `ds`, presentations of the
unnormalized operators, entire `ε`-factors and pair `L`-factors regular in the right half-plane
cut out by the exponents give a presentation of `N(σ, π, ·)` with the witnesses `ds`. -/
theorem exists_isNormalizedPresentationWith
    (hunn : UnnormalizedPresentationExistenceFor F)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hL : ∀ xs ys z, (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + S.exponentRe x + S.exponentRe y) →
      (S.pairL xs ys).denominator z ≠ 0)
    (a : Fˣ) {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) {ds : Fin B.length → List S.Param}
    (hds : IsBlockParameters S π ds) (σ : Equiv.Perm (Fin B.length)) :
    ∃ P₀ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentationWith S a σ π ds P₀ P := by
  obtain ⟨P₀, hP₀⟩ := hunn (S.selfDualMeasure a) N B π hπ σ
  have hden : P₀.den ≠ 0 := by
    obtain ⟨t, ht⟩ := P₀.den_ne_zero
    exact fun h => ht (congrFun h t)
  have hopen : IsOpen {t | normalizingNumerator S σ ds t ≠ 0} :=
    isOpen_ne_fun (normalizingNumerator_differentiable σ ds).continuous continuous_const
  obtain ⟨t, ht, ht'⟩ := (dense_ne_zero P₀.den_differentiable hden).exists_mem_open
    hopen (exists_normalizingNumerator_ne_zero hL σ ds)
  have h : ∃ t, normalizingNumerator S σ ds t ≠ 0 ∧ P₀.IsRegularAt t := ⟨t, ht', ht⟩
  refine ⟨P₀, normalizePresentation P₀ (hε a) h, hds, hP₀, fun s => ?_⟩
  change (_ : ℂ) • (normalizingDenominator S σ ds a s • P₀.num s) = _
  rw [smul_smul]
  rfl

/-- For irreducible admissible blocks of `GL_N(ℝ)` with Langlands parameters `ds`, there is a
presentation of `N(σ, π, ·)` with the witnesses `ds`, for every permutation `σ`. -/
theorem exists_realNormalizedPresentationWith (a : ℝˣ) {N : ℕ} {B : BlockShape N}
    {π : Blocks ℝ B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {ds : Fin B.length → List realParameterSystem.Param}
    (hds : IsBlockParameters realParameterSystem π ds)
    (σ : Equiv.Perm (Fin B.length)) :
    ∃ P₀ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentationWith realParameterSystem a σ π ds P₀ P :=
  exists_isNormalizedPresentationWith realUnnormalizedPresentationExistence
    realPairEpsilon_differentiable
    (fun xs ys z h => realPairLFactorRightHalfPlaneRegularity xs ys z h) a hπ hds σ

/-- For irreducible admissible blocks of `GL_N(ℂ)` with Langlands parameters `ds`,
presentations of the unnormalized operators give a presentation of `N(σ, π, ·)` with the
witnesses `ds`, for every permutation `σ`. -/
theorem exists_complexNormalizedPresentationWith
    (hunn : UnnormalizedPresentationExistenceFor ℂ) (a : ℂˣ) {N : ℕ} {B : BlockShape N}
    {π : Blocks ℂ B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {ds : Fin B.length → List complexParameterSystem.Param}
    (hds : IsBlockParameters complexParameterSystem π ds) (σ : Equiv.Perm (Fin B.length)) :
    ∃ P₀ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentationWith complexParameterSystem a σ π ds P₀ P :=
  exists_isNormalizedPresentationWith hunn complexPairEpsilon_differentiable
    (fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h) a hπ hds σ

end Langlands.NormalizedIntertwining.Archimedean
