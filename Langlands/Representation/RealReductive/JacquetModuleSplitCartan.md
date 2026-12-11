# A split Cartan subalgebra adapted to a parabolic pair

The module `Langlands.Representation.RealReductive.JacquetModuleSplitCartan` removes the
hypotheses on a Cartan subalgebra and a positive system from the chain-condition theorem for
Jacquet modules, `GKModule.wellFounded_jacquetSubmodules_of_splitCartan` (module
`JacquetModuleHighestWeight`). It replaces them with two hypotheses about `𝔤_ℂ` alone: every
Cartan subalgebra is split, and the mirror Verma right ideals of each central character are
finite in number. In the proof of Wallach, *Real Reductive Groups I* (1988), Lemma 4.1.3
(printed p. 109), the corresponding choice is a Cartan subalgebra of `𝔤_ℂ` containing `𝔞`
together with a system of positive roots compatible with the roots of `(P, A)`. Here the
choice is made from the eigenvalues of
`ad H₀`, where `H₀` is the regular element of the parabolic pair (`P.regularLie`, and
`P.regularComplex = 1 ⊗ H₀` in `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`).

## Statements

Throughout, `P` is a parabolic pair of a real reductive group, `𝔫_ℂ = P.complexNilradical`,
and `D = ad H₀` acts on `𝔤_ℂ`.

- `aeval_apply_of_apply_eq_smul`: if `f x = a x`, then `p(f) x = p(a) x` for every polynomial
  `p`.
- `complexLieAlgebra_lie_add`, `complexLieAlgebra_lie_zero`, `complexLieAlgebra_add_lie`,
  `complexLieAlgebra_zero_lie`, `complexLieAlgebra_smul_lie`, `complexLieAlgebra_lie_smul`:
  bilinearity of the bracket of `𝔤_ℂ`. They restate Mathlib's `lie_add`, `lie_zero`, `add_lie`,
  `zero_lie`, `smul_lie` and `lie_smul`. A bracket of two elements of `𝔤_ℂ` elaborates to the
  bracket of `LieAlgebra.ExtendScalars` on the tensor product, and Mathlib's lemmas do not
  match it syntactically.
- `ParabolicPair.complexLieAlgebra_induction`: a property of elements of `𝔤_ℂ` that holds for
  `0`, is closed under addition and holds for `c ⊗ x` whenever `x` is an eigenvector of
  `ad H₀` on `𝔤` (a real eigenvalue `μ`) holds for every element.
- `ParabolicPair.regularComplex_lie_tmul`: if `[H₀, x] = μ x` in `𝔤`, then
  `[1 ⊗ H₀, c ⊗ x] = μ (c ⊗ x)`. `ParabolicPair.aeval_ad_regularComplex_tmul` then gives
  `p(D)(c ⊗ x) = p(μ) (c ⊗ x)`.
- `ParabolicPair.mem_eigenvalues_of_mem_eigenspace`: the eigenvalue of a nonzero eigenvector of
  `ad H₀` on `𝔤` lies in the finite set of eigenvalues (`Module.End.finite_hasEigenvalue`).
- `ParabolicPair.regularComplex_lie_eq_zero_of_lie_lie`: `[H₀, [H₀, y]] = 0` implies
  `[H₀, y] = 0` for `y ∈ 𝔤_ℂ`.
- `ParabolicPair.mem_complexNilradical_of_lie_eq_smul`: if `[H₀, Z] = a Z` with `Re a > 0`,
  then `Z ∈ 𝔫_ℂ`.
- `ParabolicPair.lie_mem_complexNilradical_of_lie_eq_smul`: if `[H₀, E] = c E` with
  `Re c ≥ 0`, then `[E, y] ∈ 𝔫_ℂ` for every `y ∈ 𝔫_ℂ`.
- `GKModule.wellFounded_jacquetSubmodules_of_cartan`. Assume:
  - `𝔤_ℂ` is finite dimensional;
  - `X` is a finitely generated `(𝔤_ℂ, K)`-module with `X / 𝔫 X` finite dimensional;
  - every `x ∈ X` is `Z(𝔤_ℂ)`-finite (`IsEnvelopingCenterFinite`);
  - every Cartan subalgebra of `𝔤_ℂ` is split (`IsSplitCartan`);
  - for every split Cartan subalgebra `𝔥`, every real-regular `Y ∈ 𝔥` and every character
    `χ` of `Z(𝔤_ℂ)`, only finitely many linear forms `λ` on `𝔥` satisfy
    `z - χ(z) ∈ vermaIdeal 𝔥 Y λ` for all `z ∈ Z(𝔤_ℂ)`.

  Then the `𝔤_ℂ`-stable subspaces of the Jacquet module of `X` (`X.JacquetSubmodules P`)
  satisfy both the ascending and the descending chain condition (`WellFoundedLT` and
  `WellFoundedGT`).

## Proofs

- `complexLieAlgebra_induction`: induction on the tensor product. For a pure tensor `c ⊗ x`,
  `x` lies in the sum of the eigenspaces of `ad H₀` on `𝔤`, which is all of `𝔤`
  (`RealReductiveGroup.iSup_eigenspace_ad_eq_top`, since `H₀` lies in `𝔭` by
  `ParabolicPair.dagger_regular`). Induction over that supremum (`Submodule.iSup_induction`)
  finishes the proof.
- `regularComplex_lie_tmul`: the bracket of `𝔤_ℂ` on pure tensors is
  `[a ⊗ x, b ⊗ y] = ab ⊗ [x, y]` (`LieAlgebra.ExtendScalars.bracket_tmul`).
- `regularComplex_lie_eq_zero_of_lie_lie`: let `q = ∏ (t - μ)` over the nonzero eigenvalues
  `μ` of `ad H₀` on `𝔤`. Then `(q · t)(D)` vanishes on every `c ⊗ x` with `x` an eigenvector,
  hence on `𝔤_ℂ` by the induction principle. Since `q(0) ≠ 0`, write `q = q(0) + r · t`. Then
  `0 = q(D)(D y) = q(0) D y + r(D)(D² y) = q(0) D y`, so `D y = 0`.
- `mem_complexNilradical_of_lie_eq_smul`: let `p = ∏ (t - μ)` over the eigenvalues `μ ≤ 0`.
  On `c ⊗ x` with `[H₀, x] = μ x`, `p(D)` is multiplication by `p(μ)`. This is `0` when
  `μ ≤ 0` and `x ≠ 0`. When `μ > 0`, `x` lies in the nilradical
  (`ParabolicPair.mem_nilradical_of_mem_iwasawa`, module `JacquetModuleWeights`), so `c ⊗ x`
  lies in `𝔫_ℂ`. Hence `p(D)` maps `𝔤_ℂ` into `𝔫_ℂ`. On `Z`, `p(D)` is multiplication by
  `p(a) = ∏ (a - μ)`, which is nonzero because `Re (a - μ) > 0`. So
  `Z = p(a)⁻¹ p(D) Z ∈ 𝔫_ℂ`.
- `lie_mem_complexNilradical_of_lie_eq_smul`: `𝔫_ℂ` is spanned by the `d ⊗ t` with `t` in the
  nilradical. Such a `t` is a sum of eigenvectors of `ad H₀` with positive eigenvalues
  (`ParabolicPair.mem_iwasawa_of_mem_nilradical`). For such an eigenvector, with eigenvalue
  `μ > 0`, the Jacobi identity gives `[H₀, [E, d ⊗ t]] = (c + μ) [E, d ⊗ t]` with
  `Re (c + μ) > 0`. The previous result puts the bracket in `𝔫_ℂ`, and linearity extends this
  to all of `𝔫_ℂ`.
- `wellFounded_jacquetSubmodules_of_cartan`. By `regularComplex_lie_eq_zero_of_lie_lie` and
  `exists_isCartanSubalgebra_mem` (module `CartanThroughElement`), some Cartan subalgebra `𝔥`
  contains `H₀`, and `𝔥` is split by hypothesis. `exists_isRealRegular_dominant` gives a
  real-regular `Y ∈ 𝔥` such that every root with `Re χ(Y) > 0` has `Re χ(H₀) ≥ 0`. The
  hypotheses of `wellFounded_jacquetSubmodules_of_splitCartan` then hold:
  - `𝔥` normalizes `𝔫_ℂ`: `𝔥` is abelian, so `[H₀, h] = 0` for `h ∈ 𝔥`, and the previous
    result applies with `c = 0`;
  - the positive root vectors normalize `𝔫_ℂ`: a root vector `E` of a root `χ` with
    `Re χ(Y) > 0` satisfies `[H₀, E] = χ(H₀) E` with `Re χ(H₀) ≥ 0`, and the claim extends
    over the sum of root spaces by induction (`Submodule.iSup_induction`);
  - the finiteness hypothesis is the one assumed, for this `𝔥` and `Y`.
