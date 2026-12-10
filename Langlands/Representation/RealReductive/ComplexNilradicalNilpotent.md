# Nilpotence of the complexified nilradical

The module `Langlands.Representation.RealReductive.ComplexNilradicalNilpotent` proves that
the complexified nilradical `𝔫_ℂ = ℂ ⊗_ℝ 𝔫` of a parabolic pair is a nilpotent Lie algebra
(`ParabolicPair.isNilpotent_complexNilradical`, a proof of
`LieRing.IsNilpotent P.complexNilradical` for every parabolic pair `P` of a linear real
reductive group). `P.complexNilradical` is defined in the module
`Langlands.Representation.RealReductive.ComplexNilradical` as the base change of the real
nilradical, a Lie subalgebra of `R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`.

That the nilradical of a parabolic subalgebra is nilpotent is standard. Wallach,
*Real Reductive Groups I* (1988), uses it in the proof of Theorem 4.1.5 (printed p. 111),
where he applies the Artin–Rees property of Proposition 0.6.4 (printed p. 15) to `𝔫U(𝔫)`;
the proof of that proposition needs `𝔫_j = 0` for `j` large, `𝔫_j` being the lower central
series. The proof here is the usual eigenvalue argument.

## The argument

The Library describes the real nilradical by the regular element `H₀ = P.regularLie`:
`nilradical_comap_eq_iwasawaNilpotentSpace` (module
`Langlands.Representation.Archimedean.ParabolicRootDecomposition`) says that its elements in
`𝔤` form `R.iwasawaNilpotentSpace H₀`, the sum of the eigenspaces of `ad H₀` for positive
real eigenvalues.

1. `lie_mem_eigenspace_add`: `ad H` is a derivation, so the bracket of eigenvectors for `μ`
   and `ν` is an eigenvector for `μ + ν`.
2. `exists_eigenspace_filtration`: in a finite-dimensional real Lie algebra `L`, for
   `H ∈ L`, let `δ > 0` be the smallest positive eigenvalue of `ad H` (or `δ = 1` if there is
   none) and `b` a bound for all eigenvalues. With `F k` the sum of the eigenspaces for
   eigenvalues `≥ (k + 1) δ`, the positive eigenspaces lie in `F 0`, bracketing an element of
   a positive eigenspace with `F k` lands in `F (k + 1)` by step 1, and `F N = 0` once
   `N δ > b`.
3. `isNilpotent_of_filtration`: over a commutative ring, a Lie subalgebra `n` with
   `n ⊆ F 0`, `⁅n, n ∩ F k⁆ ⊆ F (k + 1)` and `F N = 0` is nilpotent: by induction the `k`-th
   term of the lower central series of `n` lies in `F k`, so the `N`-th term is `0`
   (`LieModule.isNilpotent_iff`).
4. `ParabolicPair.isNilpotent_complexNilradical` applies step 3 to `n = 𝔫_ℂ` and the base
   changes `ℂ ⊗ F k` of the filtration of step 2 for `H₀`. The conditions are checked on pure
   tensors `c ⊗ y`, using `⁅c ⊗ x, d ⊗ y⁆ = c d ⊗ ⁅x, y⁆`, and `ℂ ⊗ F N = ℂ ⊗ 0 = 0`.
