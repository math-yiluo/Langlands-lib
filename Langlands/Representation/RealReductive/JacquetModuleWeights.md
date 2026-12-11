# Generalized eigenspaces of `H₀` on the Jacquet module

The module `Langlands.Representation.RealReductive.JacquetModuleWeights` concerns a
`(𝔤_ℂ, K)`-module `X`, a parabolic pair `P` with regular element `H₀ = P.regularLie` and
complexified nilradical `𝔫_ℂ = P.complexNilradical`, and the subspaces
`𝔫^k X = X.nilradicalPower P k`, under the hypothesis that `X / 𝔫 X` is finite dimensional
(an instance argument `[FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]`). It proves:

- `finiteDimensional_quotient_nilradicalPower`: every `X / 𝔫^k X` is finite dimensional,
  and so is the space `(𝔫^k X)^⊥` of forms vanishing on `𝔫^k X`
  (`finiteDimensional_dualAnnihilator_nilradicalPower`);
- `exists_nilradicalPower_of_genEigen`: for every `c ∈ ℂ` there is `k₀` such that every
  form `λ` in the Jacquet module `X.jacquetModule P` with `λ ∘ (π(H₀) - c)^m = 0` for some
  `m` vanishes on `𝔫^{k₀} X`;
- `finiteDimensional_of_genEigen`: hence a subspace of the Jacquet module made of
  generalized eigenvectors of the transpose of `π(H₀)` for one eigenvalue `c` is finite
  dimensional.

This is the weight argument in the proof of Wallach, *Real Reductive Groups I* (1988),
Lemma 4.1.4 (printed pp. 110–111), which checks condition (i) of Lemma 4.1.3 for the
Jacquet module: Wallach filters the Jacquet module by the forms killed by `𝔫^j`, notes that
the weights of `𝔞` on the `j`-th layer are shifted from those on the first layer by `j - 1`
roots of `(P, A)`, and concludes by evaluating the weights on an `H ∈ 𝔞` on which these roots
take values at least 1. Here the
single operator `π(H₀)` takes the place of `𝔞`, and the weights are controlled through
polynomials in `π(H₀)`.

## Polynomial algebra

- `aeval_apply_of_intertwine`: if `A ∘ f = f ∘ B`, then `p(A) ∘ f = f ∘ p(B)` for every
  polynomial `p` (induction on `p`).
- `aeval_mem_of_stable`: a polynomial in `h` preserves every `h`-stable subspace.
- `dual_vanish_of_coprime`: let `N' ⊆ N` be subspaces with `N'` stable under `h`,
  `q(h) N ⊆ N'` with `q(c) ≠ 0`, and `λ` a linear form vanishing on `N'` with
  `λ ∘ (h - c)^m = 0`. Then `λ` vanishes on `N`: `q` and `(t - c)^m` are coprime, so
  `a q + b (t - c)^m = 1`, and `x = a(h) q(h) x + (h - c)^m b(h) x` for `x ∈ N`.

## The operator `π(H₀)`

- `ParabolicPair.regularComplex`: the element `1 ⊗ H₀` of `𝔤_ℂ`.
- `ParabolicPair.mem_iwasawa_of_mem_nilradical`, `mem_nilradical_of_mem_iwasawa`: the
  elements of `𝔤` in the real nilradical are those of the sum of the eigenspaces of `ad H₀`
  for positive eigenvalues (`nilradical_comap_eq_iwasawaNilpotentSpace`, module
  `Langlands.Representation.Archimedean.ParabolicRootDecomposition`).
- `lie_regularLie_mem_nilradical`, `lie_regularComplex_mem_complexNilradical`: `ad H₀`
  preserves `𝔫` and `𝔫_ℂ`.
- `lieAction_mem_nilradicalPower_of_normalizes`, `regular_mem_nilradicalPower`: an element
  of `𝔤_ℂ` normalizing `𝔫_ℂ`, in particular `H₀`, preserves every `𝔫^k X` (induction on
  `k`, using `π(Y) π(y) = π(y) π(Y) + π(⁅Y, y⁆)`).
- `regular_lieAction_tmul`: for `y` in the eigenspace of `ad H₀` for `μ` and `c ∈ ℂ`,
  `π(H₀) π(c ⊗ y) = π(c ⊗ y) (π(H₀) + μ)`.

## Finite dimensionality of `X / 𝔫^k X`

`finiteDimensional_quotient_nilradicalPower`: with `b_1, …, b_n` a basis of `𝔫_ℂ`, if `D`
is finite dimensional with `𝔫^j X ⊆ D + 𝔫^{j+1} X`, then `𝔫^{j+1} X ⊆ D' + 𝔫^{j+2} X` with
`D' = Σ_i π(b_i) D`; for `j = 0`, `D` is a complement of `𝔫 X`. Adding these up gives a
finite-dimensional `E` with `E + 𝔫^k X = X`, and `E → X / 𝔫^k X` is onto. The space
`(𝔫^k X)^⊥` is the dual of `X / 𝔫^k X` (`Submodule.dualQuotEquivDualAnnihilator`).

## The layer polynomials

`exists_layer_polynomial`: there are `δ > 0` and `r₀ ∈ ℝ` such that for every `j` there is a
polynomial `q_j` with `q_j(π(H₀)) 𝔫^j X ⊆ 𝔫^{j+1} X` and no root of real part
`< j δ + r₀`.

- `q_0` is the characteristic polynomial of the operator induced by `π(H₀)` on the
  finite-dimensional `X / 𝔫 X` (Cayley–Hamilton, `LinearMap.aeval_self_charpoly`), and
  `r₀` is a lower bound of the real parts of its roots.
- `M` is the finite set of positive eigenvalues of `ad H₀` on `𝔤`
  (`Module.End.finite_hasEigenvalue`), `δ` its least element (`δ = 1` if `M` is empty), and
  `q_{j+1}(t) = ∏_{μ ∈ M} q_j(t - μ)`. A root of `q_{j+1}` is `c` with `c - μ` a root of
  `q_j`, so its real part is `≥ j δ + r₀ + μ ≥ (j + 1) δ + r₀`.
- `𝔫^{j+1} X` is spanned by the `π(c ⊗ y) z` with `z ∈ 𝔫^j X` and `y` in the eigenspace of
  `ad H₀` for some `μ ∈ M`. By `regular_lieAction_tmul`,
  `q_{j+1}(π(H₀)) π(c ⊗ y) z = π(c ⊗ y) r(π(H₀)) q_j(π(H₀)) z` with
  `r(t) = ∏_{μ' ∈ M, μ' ≠ μ} q_j(t + μ - μ')`; here `q_j(π(H₀)) z ∈ 𝔫^{j+1} X`, `r(π(H₀))`
  preserves `𝔫^{j+1} X`, and `π(c ⊗ y)` maps `𝔫^{j+1} X` into `𝔫^{j+2} X`.

## Generalized eigenvectors

`exists_nilradicalPower_of_genEigen`: choose `k₀` with `k₀ δ + r₀ > Re c`, so that
`q_j(c) ≠ 0` for all `j ≥ k₀`. A form `λ` in the Jacquet module vanishes on some `𝔫^k X`
(`mem_jacquetModule_iff`, module `JacquetModuleLieStable`), hence on `𝔫^{k₀ + k} X`. If
`λ ∘ (π(H₀) - c)^m = 0` and `λ` vanishes on `𝔫^{j+1} X` with `j ≥ k₀`, then
`dual_vanish_of_coprime` with `q = q_j` shows that `λ` vanishes on `𝔫^j X`; descending
from `k₀ + k` gives that `λ` vanishes on `𝔫^{k₀} X`. `finiteDimensional_of_genEigen` follows
from `finiteDimensional_dualAnnihilator_nilradicalPower`.
