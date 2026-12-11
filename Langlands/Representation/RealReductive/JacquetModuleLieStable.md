# Stability of the Jacquet module under the Lie algebra

The module `Langlands.Representation.RealReductive.JacquetModuleLieStable` proves that the
Jacquet module `X^*[𝔫] = X.jacquetModule P` of a `(𝔤_ℂ, K)`-module `X` with respect to a
parabolic pair `P` is stable under the transposes `λ ↦ λ ∘ π(Y)` of all operators `π(Y)`,
`Y ∈ 𝔤_ℂ` (`GKModule.isLieStableDual_jacquetModule`, a proof of
`X.IsLieStableDual (X.jacquetModule P)`). This is the first assertion of Wallach,
*Real Reductive Groups I* (1988), Lemma 4.1.4 (printed p. 110). `jacquetModule`,
`IsLieStableDual` and the subspaces `X.nilradicalPower P k = 𝔫_ℂ^k X` are defined in the
modules `Langlands.Representation.RealReductive.JacquetModule` and
`Langlands.Representation.RealReductive.ComplexNilradical`.

Wallach's proof: by his Lemma 2.2.6(1) there is `p` with `(ad 𝔫)^p 𝔤 = 0`, and he concludes
that a form `μ ∈ V^*` with `𝔫^k μ = 0` satisfies `𝔫^{k+p} 𝔤 μ = 0`: each Lie operator sends a
form killed by `𝔫^k` to a form killed by `𝔫^{k+p}`. The proof here establishes the primal form
of this estimate, `π(Y) 𝔫^{j+p} X ⊆ 𝔫^j X` for all `Y ∈ 𝔤_ℂ` and all `j`
(`exists_lieAction_mem_nilradicalPower`), from which the statement on forms is immediate. In
place of `(ad 𝔫)^p 𝔤 = 0` it uses an explicit filtration of `𝔤_ℂ` built from the eigenvalues of
`ad H₀`, `H₀ = P.regularLie`.

## Contents

- `exists_eigenspace_filtration_of_iSup_eq_top`: let `H` be an element of a
  finite-dimensional real Lie algebra `L` such that `L` is the sum of the eigenspaces of
  `ad H` (real eigenvalues). Let `δ > 0` be the smallest positive eigenvalue (or `δ = 1` if
  there is none), `c` a lower bound and `b` an upper bound of the eigenvalues, and `F k` the
  sum of the eigenspaces for eigenvalues `≥ k δ + c`. Then `F 0 = L`, `F N = 0` once
  `N δ > b - c`, and bracketing with an element of a positive eigenspace maps `F k` into
  `F (k + 1)` (the bracket of eigenvectors for `μ` and `ν` is an eigenvector for `μ + ν`,
  `lie_mem_eigenspace_add` in `ComplexNilradicalNilpotent`).
- `ParabolicPair.exists_complexLieAlgebra_filtration`: the base change to `ℂ` of this
  filtration for `H₀` gives `F : ℕ → Submodule ℂ 𝔤_ℂ` and `N` with `F 0 = ⊤`, `F N = ⊥` and
  `⁅y, F k⁆ ⊆ F (k + 1)` for `y ∈ 𝔫_ℂ`. It uses that `𝔤` is the sum of the eigenspaces of
  `ad H₀` (`RealReductiveGroup.iSup_eigenspace_ad_eq_top` in
  `Langlands.Representation.RealReductive.IwasawaLieAlgebra`, applicable since
  `P.dagger_regular` puts `H₀` in `𝔭`) and that the real nilradical consists of the
  elements of the positive eigenspaces (`nilradical_comap_eq_iwasawaNilpotentSpace`).
- `nilradicalPower_succ_le`, `nilradicalPower_antitone`: `𝔫^{k+1} X ⊆ 𝔫^k X`.
- `lieAction_mem_nilradicalPower_succ`: `π(Y) 𝔫^k X ⊆ 𝔫^{k+1} X` for `Y ∈ 𝔫_ℂ`.
- `lieAction_mem_nilradicalPower_of_filtration`: for `Y ∈ F (p - i)` (with `F p = ⊥`),
  `π(Y) 𝔫^{j+i} X ⊆ 𝔫^j X`. Outer induction on `i`, inner induction on `j`. For `i = 0`,
  `Y ∈ F p = 0`. In the step from `i` to `i + 1`, the case `j = 0` is trivial
  (`𝔫^0 X = X`). For `j + 1`, let `Y ∈ F (p - (i + 1))`; the space
  `𝔫^{(j+1)+(i+1)} X` is spanned by the vectors `π(y) z` with `y ∈ 𝔫_ℂ` and
  `z ∈ 𝔫^{(j+1)+i} X`, and `π(Y) π(y) z = π(y) π(Y) z + π(⁅Y, y⁆) z`. Since
  `z ∈ 𝔫^{j+(i+1)} X`, the inner induction hypothesis (at `j`) gives `π(Y) z ∈ 𝔫^j X`, so the
  first term lies in `𝔫^{j+1} X`. The bracket `⁅Y, y⁆ = -⁅y, Y⁆` lies one step further down
  the filtration, in `F (p - i)`, so the outer induction hypothesis (at `i`, applied with
  `j + 1`) puts the second term in `𝔫^{j+1} X`.
- `exists_lieAction_mem_nilradicalPower`: there is `p` with `π(Y) 𝔫^{j+p} X ⊆ 𝔫^j X` for
  all `Y ∈ 𝔤_ℂ` and all `j` (the case `i = p`, `F 0 = ⊤`).
- `mem_jacquetModule_iff`: a linear form lies in the Jacquet module exactly when it vanishes
  on some `𝔫^k X` (the union `⨆ k, (𝔫^k X)^⊥` is directed).
- `isLieStableDual_jacquetModule`: if `λ` vanishes on `𝔫^k X`, then `λ ∘ π(Y)` vanishes on
  `𝔫^{k+p} X`.
