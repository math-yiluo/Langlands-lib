# A test function on a local division algebra and its Fourier transform

Module `Langlands.Automorphic.DivisionMemberGammaTest`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

Let `K` be a nonarchimedean local field and `D` a central division algebra over `K` with
`dim_K D = n²`, with the module topology over `K`, and let `ψ` be a nontrivial unitary additive
character of `K`. The Library's transform on a simple algebra (module
`Langlands.Automorphic.DivisionMemberGammaFactor`) is
`simpleFourier ψ n μ Φ (y) = ∫ Φ(x) ψ(τ(y x)) dμ(x)` with `τ = reducedTraceOf n`, where
`reducedTraceOf n x = (n : K)⁻¹ Tr_{D/K}(x ·)` is the Library definition (and is `0` when the
characteristic of `K` divides `n`, as `(n : K)⁻¹ = 0` then). Since the trace of left
multiplication on `D` is `n` times the reduced trace, `τ` is the reduced trace of `D` whenever
`(n : K) ≠ 0`, in particular when `K` has characteristic `0` as in every application here. Then
the pairing `ψ(τ(y x))` is the reduced-trace pairing of Godement–Jacquet (3.1), and
`simpleFourier ψ n μ` is their transform when `μ` is the self-dual Haar measure fixed below (3.1).
For `μ = c μ_sd` with `c > 0` and `μ_sd` self-dual, `simpleFourier ψ n μ Φ = c · simpleFourier ψ n μ_sd Φ`.
The module computes enough about
the transform of one test function to read off orders of gamma factors in
`Langlands.Automorphic.DivisionMemberGammaOrder`. The lattices `lattice K D j` and the subgroups
`unitLattice K D ℓ` are those of `Langlands.Algebra.LocalDivisionLattices`.

## The trace pairing

* `reducedTraceLinear K n`: `reducedTraceOf n` as a `K`-linear map, `x ↦ (n : K)⁻¹ Tr_{D/K}(x ·)`
  (`reducedTraceLinear_apply`). `reducedTraceOf_add`, `reducedTraceOf_mul_comm`
  (`Tr(L_{xy}) = Tr(L_x L_y) = Tr(L_y L_x)`) and `reducedTraceOf_one`
  (`τ(1) = n⁻¹ n²` when `dim_K D = n²`).
* `traceBicharacter ψ n x y = ψ(τ(x y))`, and `simpleFourier_eq_bicharacterFourier`: the transform
  `simpleFourier` is the transform `bicharacterFourier` of the Library's Fourier analysis for
  self-dual bicharacters (`Langlands.HarmonicAnalysis.Bicharacter.Fourier`).
* `isSelfDualBicharacter_traceBicharacter` (for `K` of characteristic `0` and `dim_K D = n²`): the
  bicharacter is self-dual. This is `isSelfDualBicharacter_of_symm` for the symmetric bilinear form
  `(x, y) ↦ τ(x y)`, which is non-degenerate because `τ(y⁻¹ y) = τ(1) = n ≠ 0`.
* `exists_traceBicharacter_trivial`: there is `m₁ : ℕ` with `ψ(τ(y x)) = 1` for all
  `y ∈ lattice K D m₁` and `x ∈ lattice K D 0`. The bicharacter is locally constant, so it is `1`
  near `(0, x)` for each `x`; the tube lemma over the compact set `lattice K D 0` gives a
  neighbourhood of `0`, which contains a lattice.

## The test function

* `SchwartzBruhatProof.cosetIndicator L c` gives the indicator `x ↦ 1_L(x - c)` of the coset `c + L` of an additive
  subgroup, a Schwartz–Bruhat function when `L` is compact and open
  (`cosetIndicator_mem_schwartzBruhat`).
* `testFunction K D k a = 1_{1 + L} - 1_{a + L}` with `L = lattice K D (k + 1)`, and the
  Schwartz–Bruhat function `testSB K D k a`. Where it is nonzero, `x ∈ 1 + L` or `x ∈ a + L`
  (`testFunction_ne_zero`), so it vanishes outside `lattice K D 0` when `a ∈ lattice K D 0`
  (`mem_lattice_zero_of_testFunction_ne_zero`).

## Integrals and Fourier transform

For an additive Haar measure `μ` on `D`:

* `integral_cosetIndicator`: `∫ 1_{c + L} dμ = μ(L)`, by translation invariance; hence
  `integral_testFunction`: `∫ testFunction dμ = 0`.
* `simpleFourier_testFunction_eq_zero`: if `a ∈ lattice K D 0` and `ψ(τ(y x)) = 1` for all
  `x ∈ lattice K D 0`, then the transform of the test function vanishes at `y`: the test function
  vanishes outside `lattice K D 0`, so the integrand is the test function itself, of integral `0`.
* `simpleFourier_testFunction_mul_right`: if `a ∈ lattice K D 0` and `ψ(τ(y (u - 1) x)) = 1` for
  all `x ∈ lattice K D 0`, the transform takes the same value at `y u` and at `y`, since
  `τ(y u x) = τ(y x) + τ(y (u - 1) x)` and the test function vanishes outside `lattice K D 0`.
  Without the hypothesis on `a` both statements fail: for `K = D = ℚ_p` (`n = 1`), `ψ` trivial on
  `ℤ_p` and not on `p⁻¹ℤ_p`, `k = 0` and `a = p⁻¹`, the transform at `y = 1` is
  `μ(pℤ_p) (1 - ψ(p⁻¹)) ≠ 0` although `y` pairs trivially with `ℤ_p`; and for `u = p`, `y (u - 1)`
  lies in `ℤ_p`, but the transform at `y u = p` is `μ(pℤ_p) (1 - ψ(1)) = 0`.
* `simpleFourier_testFunction_mem`: the transform is a Schwartz–Bruhat function, by
  `bicharacterFourier_mem` for the self-dual bicharacter.

## Sources

The Fourier transform and the zeta integrals are those of R. Godement, H. Jacquet, *Zeta
Functions of Simple Algebras*, Lecture Notes in Mathematics 260, 1972, §3, printed pp. 29–31
(retained source `godement-jacquet-1972-zeta-simple-algebras`), as encoded in
`Langlands.Automorphic.DivisionMemberGammaFactor`. The test function and the computations are
internal.
