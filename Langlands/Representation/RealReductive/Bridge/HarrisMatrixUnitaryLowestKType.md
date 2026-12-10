# The distinguished lowest compact type from the general discrete-series statements

Module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryLowestKType`, namespace
`Langlands.RealReductive`.

Let `R₀ = (clozelNoncompactUnitary n).zeroReductive (clozelNoncompactUnitary_isInnerType n)` be
the real reductive structure on `⁰G` of `U(n - 1, 1)`. Its diagonal compact Cartan subalgebra is
`𝔱 = harrisDiagonalCartan n`, whose elements are the `diag(i t)` with `t ∈ ℝⁿ`. The complexified
Lie algebra of `R₀` is identified with `∏_{Unit} 𝔤𝔩_n(ℂ) = HarrisUnitaryLieAlgebra n Unit` by
`φ = harrisZeroLieHom n`. The form `harrisDiagonalForm n w` on `𝔱` sends `diag(i t)` to
`i Σ_a w_a t_a`. For a Harris matrix realization `T`, the module
`…Bridge.HarrisMatrixUnitaryHarishChandraModule` defines the Lie action `harrisZeroLieAction T`
on the Harish-Chandra space `HC T` of the representation `harrisMatrixZeroRepresentation T` of
`⁰G`. It also defines the linear equivalence `e = harrisZeroHarishChandraEquiv T` of `HC T` with
the finite vectors `Vfin T` of `T`.

The module defines one statement and proves it:

- `HarrisDistinguishedLowestKTypeFromGeneralStatement n`: for `U(n - 1, 1)`, two general
  statements imply the distinguished-place statement
  `Bridge.HarrisDistinguishedDiscreteSeriesLowestKTypeStatement n`. The two statements are the
  lowest `K`-type statement `DiscreteSeriesLowestKTypeStatement (clozelNoncompactUnitary n)`
  (Borel–Wallach II.5.2) and the parametrization statement
  `DiscreteSeriesParametrizationStatement (clozelNoncompactUnitary n)` (Harish-Chandra's
  theorem). Lean: an implication between the three `Prop`s, at universes `0, 0, h` for the two
  general statements (the algebra and the group of `clozelNoncompactUnitary n` live in `Type`, and
  the Hilbert spaces in `Type h`) and `a, h` for the distinguished statement.
- `harrisDistinguishedDiscreteSeriesLowestKType_of_general`: proof of that implication.

The rest of the module consists of general lemmas and the coordinate lemmas the proof uses.

## General lemmas

- `RealReductiveGroup.mem_weight_inf_rootKernel_iff R 𝔱 Δₖ dπ ν x`: for any real reductive group
  `R`, a vector `x` lies in the meet of the kernels of the `dπ(1 ⊗ X) - ν(X)` (`X ∈ 𝔱`) and of the
  `dπ(Y)` (`Y` in a root space of a form in `Δₖ`) iff `dπ(1 ⊗ X) x = ν(X) x` for all `X ∈ 𝔱` and
  `dπ(Y) x = 0` for all such `Y`. The meet is written out exactly as in the definition of the
  compact highest weight space in `…RealReductive.DiscreteSeriesLowestKTypeStatement`, so the lemma
  rewrites membership in that space.
- `finrank_eq_of_forall_mem_iff e h`: if a linear equivalence `e : M ≃ₗ[ℂ] N` satisfies
  `y ∈ S ↔ e y ∈ D` for all `y`, then `finrank S = finrank D`.
- `exists_grading_of_injective_re hw`: if `j ↦ Re w_j` is injective, there is an injective
  `c : Fin n → ℤ` with `c b < c a ↔ Re w_b < Re w_a` for all `a, b`. Proof: `c j` is the number of
  `b` with `Re w_b < Re w_j`.

## Coordinates on the Harish-Chandra module

Write `E_ab = harrisRootVector () a b` and `𝔨 = harrisUnitaryCompactLie n Unit ()`.

- `harrisZeroLieHom_one_tmul_eq_sum X`: for `X ∈ 𝔱`, `φ(1 ⊗ X) = Σ_a X_aa E_aa`, where
  `X_aa = harrisDiagonalMatrix n X a a`.
- `harrisZeroHarishChandraEquiv_harrisZeroLieAction T Y x`:
  `e(harrisZeroLieAction T Y x) = T.lie (φ Y) (e x)`.
- `eq_harrisZeroLieAction_of_isHarishChandraModuleOf T hHC`: if `(ρ, dπ)` is a Harish-Chandra
  module structure on `HC T` for `harrisMatrixZeroRepresentation T` (`IsHarishChandraModuleOf`),
  then `dπ = harrisZeroLieAction T`. Both agree on the elements `1 ⊗ X` with `X` real, since both
  are given there by the derivative of the representation. Every element of the complexification
  has the form `1 ⊗ X₁ + i (1 ⊗ X₂)` (`exists_eq_one_tmul_add_I_tmul`), and both maps are
  `ℂ`-linear.
- `harris_weight_iff T wt x`: `harrisZeroLieAction T (1 ⊗ X) x = harrisDiagonalForm n wt X • x`
  for all `X ∈ 𝔱` iff `T.lie E_aa (e x) = wt_a • e x` for all `a`. The forward direction evaluates
  at `X = harrisDiagonalElement n (Pi.single a 1)` and cancels the factor `i`. The converse
  expands `φ(1 ⊗ X)` with `harrisZeroLieHom_one_tmul_eq_sum`.
- `harris_rootKernel_iff hcw T x`: let `c b < c a ↔ Re w_b < Re w_a` for all `a, b` (`hcw`). Then
  the root spaces of the compact roots positive on `harrisDiagonalForm n w` all kill `x` iff
  `T.lie E_ab (e x) = 0` whenever `c b < c a` and `E_ab ∈ 𝔨`. This uses the description of the
  compact positive roots (`compactPositiveRoots_harrisDiagonalForm`) and of their root spaces
  (`mem_rootSpace_harrisDiagonalRoot_iff`: the root space of `e_a - e_b` is mapped by `φ` onto
  `ℂ E_ab`).
- `harris_mem_iff hcw T wt x`: the conjunction of the two preceding left-hand sides holds iff
  `e x ∈ Bridge.harrisDistinguishedCompactHighestWeightSpace T c wt`. That space consists of the
  vectors killed by the `E_ab` with `c b < c a` and `E_ab ∈ 𝔨` on which each `E_aa` acts by
  `wt_a`.
- `harris_low_eq hcw hw`: let `Δ` be the set of roots positive on `λ = harrisDiagonalForm n w`,
  let `Δₖ` be its compact part, and let `w = ν + gradingRho c` (`hw`). Then
  `λ + ρ(Δ) - 2 ρ(Δₖ) = harrisDiagonalForm n (ν + 2ρ_n)`, where
  `2ρ_n = harrisPositiveNoncompactRootSum () (fun _ => c) ()`, the sum of `e_a - e_b` over the
  pairs with `c b < c a` and `E_ab ∉ 𝔨`. Proof: `ρ(Δ)` is the diagonal form of `gradingRho c`
  (`harris_rho_positiveRootsOfForm`). `ρ(Δₖ)` is the diagonal form of half the sum of the
  `e_a - e_b` over the compact pairs with `c b < c a` (`rho_image_harrisDiagonalRoot`). The
  identity `ν + 2 ρ_c - 2 ρ_k = ν + 2ρ_n` is then checked coordinatewise.
- `harris_exists_counts hcw roots hroots`: a list `roots` of roots positive on
  `harrisDiagonalForm n w` sums to the diagonal form of `Σ_{a,b} N_ab (e_a - e_b)` for some
  `N : Fin n → Fin n → ℕ` with `N_ab = 0` whenever `c a ≤ c b`. Proof by induction on the list,
  using `mem_positiveRootsOfForm_harrisDiagonalForm`: each positive root is `e_a - e_b` with
  `Re w_b < Re w_a`.

## Proof of the statement

Let `T` and a Haar measure `μ` on the matrix group pass the matrix discrete-series test. Let `ξ` be
a nonzero finite-dimensional module with the infinitesimal character of `T.lie`. Give `⁰G` its
Borel σ-algebra. The image measure `μ' = μ.map (harrisZeroGroupEquiv n)` is a Haar measure on `⁰G`
(`isHaarMeasure_map_harrisZeroGroupEquiv`). `harrisMatrixZeroRepresentation T` is irreducible
(`harrisMatrixZeroRepresentation_isIrreducible`) and a discrete series for `μ'`
(`isDiscreteSeries_harrisMatrixZeroRepresentation`). `⁰G` of `clozelNoncompactUnitary n` is
connected (`connectedSpace_harrisMatrixNoncompactUnitary_zeroGroup`).

1. The parametrization statement, applied to `μ'` and the compact Cartan subalgebra `𝔱`
   (`isCompactCartan_harrisDiagonalCartan`), gives a regular parameter `λ` of the representation.
   It also gives a Harish-Chandra module structure `(ρ, dπ)` on `HC T` and a character `χ`. The
   character `χ` is the infinitesimal character of `λ` (`IsInfinitesimalCharacterOfParameter`),
   and the centre acts on the Harish-Chandra module by `χ`. Every form on `𝔱` is a diagonal form
   (`eq_harrisDiagonalForm`), so `λ = harrisDiagonalForm n w`, and
   `dπ = harrisZeroLieAction T` by `eq_harrisZeroLieAction_of_isHarishChandraModuleOf`.
2. Regularity means that `j ↦ Re w_j` is injective (`isRegularParameter_harrisDiagonalForm_iff`).
   `exists_grading_of_injective_re` then gives the injective grading `c` of the conclusion.
3. The lowest `K`-type statement, applied to the same data, gives `finrank = 1` for the compact
   highest weight space of `low = λ + ρ(Δ) - 2ρ(Δₖ)`. It also gives the description of every
   compact highest weight `ν'` with a nonzero space as `low + Σ roots` for a list of roots in `Δ`.
   The first fact makes `HC T`, hence `Vfin T`, nontrivial.
4. Let `v` be a highest weight vector of `ξ` of weight `ν` for the order of `c`. Then
   `harrisDiagonalForm_eq_add_gradingRho` (module `…Bridge.HarrisMatrixUnitaryInfinitesimalParameter`)
   gives `w = ν + gradingRho c`, so `low = harrisDiagonalForm n (ν + 2ρ_n)` by `harris_low_eq`.
5. Multiplicity one: by `finrank_eq_of_forall_mem_iff` for `e`,
   `RealReductiveGroup.mem_weight_inf_rootKernel_iff`, `harris_low_eq` and `harris_mem_iff`, the
   space `harrisDistinguishedCompactHighestWeightSpace T c (ν + 2ρ_n)` has the dimension of the
   compact highest weight space of `low`, which is `1`.
6. Other weights: let `x ≠ 0` lie in `harrisDistinguishedCompactHighestWeightSpace T c wt`. Then
   `e⁻¹ x` is a nonzero vector of the compact highest weight space of `harrisDiagonalForm n wt`
   (`harris_mem_iff`, `RealReductiveGroup.mem_weight_inf_rootKernel_iff`). Step 3 writes this form
   as `low + Σ roots`. `harris_exists_counts` and `harris_low_eq` turn this into an equality of
   diagonal forms. `harrisDiagonalForm_injective` gives
   `wt_j = ν_j + 2ρ_n,j + Σ_{a,b} N_ab (δ_ja - δ_jb)` with `N_ab = 0` whenever `c a ≤ c b`.

Eight declarations use `set_option maxHeartbeats 1600000 in`: the seven coordinate lemmas from
`harrisZeroHarishChandraEquiv_harrisZeroLieAction` through `harris_exists_counts`, and the main
theorem. They elaborate terms in the large structure `R₀`.

## Provenance

The statement is derived. It specializes the general statements to `U(n - 1, 1)` with its diagonal
compact Cartan subalgebra. It reads their conclusions in the matrix coordinates of the
distinguished statement. Borel and Wallach (2000), II.5.1–5.2, printed p. 40, give the lowest
weight `λ + ρ - 2ρₖ` and both multiplicity assertions. In the finite-dimensional
infinitesimal-character setting of II.5.3 (b), printed p. 41, the highest weight is `ν = λ - ρ`,
and the lowest weight reads `ν + 2ρₙ` with `ρₙ = ρ - ρₖ`. Here `ρ` is `ρ_c` in the coordinates of
the grading `c`, and `ν + 2ρₙ` is computed by `harris_low_eq`.

## References

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, second edition, AMS, 2000, II.5.1–5.3, printed pp. 40–41.
- Harish-Chandra, *Discrete Series for Semisimple Lie Groups II. Explicit Determination of the
  Characters*, Acta Math. 116 (1966), §1, printed pp. 3–4, and Theorem 16, printed p. 96 (the
  parametrization of the discrete series).
