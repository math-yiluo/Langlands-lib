# Level purity and regular Hecke isolation on the Harris CM tower

The two propositions are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`.
Write `K_U` for the ordinary compact open subgroup `(inverseOpposite U.obj).subgroup`
at a small level `U`.

## `CMHarrisLambdaLevelFrobeniusPurityStatement`

Assume `A` is a division algebra and the algebraic coefficient representation
`ρ` on `W` is absolutely irreducible. The scalar similitude `t ∈ Kˣ` acts on `W`
by `t^w` for the same integer `w` and with the same scalar action as in
[`CMHarrisKottwitzTraceComparisonStatement`](HarrisTaylorCMKottwitzTraceComparison.md).

One finite set `S` of rational primes serves every coefficient place and every
cohomological degree. Let `p₀ ∉ S` be unramified in `F`, let
`θ : ℂ → ℚ̄_{p₀}`, and let `λ` be a place of `K` over `ℓ ≠ p₀`. The distinguished
embedding of `F` from the Harris CM-type section and `θ` give the place `v_θ`
of `F`. The operator in the statement is the chosen geometric Frobenius lift
at `v_θ` acting on the `K_U`-fixed vectors `N^i_λ` of the degree-`i` tower
cohomology over `K_λ`. For every field embedding `ι : K_λ → ℂ` and every `i`,
each eigenvalue of the scalar-extended operator is an
`IsWeilNumber (Ideal.absNorm v_θ.asIdeal) ((i : ℤ) + w)`. Thus it is algebraic
over `ℚ` and all its complex conjugates have absolute value
`|k(v_θ)|^((i+w)/2)`.

Kottwitz's first paragraph of §5, printed p. 661, gives the smooth projective
model and the pointwise purity calculation on the special fibre. The scalar
weight in that calculation is the weight of the lisse coefficient sheaf.
Smooth proper specialization relates the Frobenius actions. Deligne's
Corollaire 3.3.6 applies to the image of compactly supported cohomology in
ordinary cohomology, which is all of ordinary cohomology in the proper case.
This yields weight `i + w` on the level cohomology. Kottwitz uses those weights
to separate the degrees in §6, (6.1), printed p. 664.

## `CMHarrisRegularSupportAutomorphicIsolationStatement`

Assume `A` is a division algebra, `3 ≤ n` or there is a second real place,
and `ρ` is absolutely irreducible of regular highest weight. The signature
clause is the reflex-field condition of the right-frame trace comparison.
For an embedding `j : K → ℂ`, the input `π_f` is admissible, absolutely
irreducible, has a nonzero `K_U`-fixed vector, and occurs as a cohomological
automorphic finite part in degree `n − 1` with coefficients `ρ` through `j`.

The statement chooses an auxiliary rational prime `q₀`, a chart there, a
place `w` of `F` above `q₀`, a subgroup `L_q` of `G(ℚ_{q₀})`, and a small level
`U'` obtained by intersecting `K_U` with the inverse image of `L_q` under
localization at `q₀`. It gives a positive integer `e`, a finite set `S₁` of
rational primes, and finite double-coset presentations of complex Hecke
elements `h_m` at `K_{U'}`. `HasRegularSupportAt` requires every double coset
with nonzero coefficient in each presentation to have separable characteristic
polynomial at `w` throughout the coset. In the Hecke algebra `h_m = h_1^m` for
`m ≥ 1`. The support condition also allows the zero element at `m = 0`.

For every positive `m`, every `p₀ ∉ S₁` unramified in `F`, every unramified
chart at `p₀` whose level `L_p` gives a product decomposition of `K_{U'}`, and
every factorization `π_f ≃ π_{p₀} ⊗ π^{p₀}`, the statement tests every
`f : LevelHeckeAlgebra ℚ L_p`. In degree `i`, the space `M^i` is the
`K_{U'}`-fixed part of the direct sum of relative automorphic cohomologies
over the characters of the positive real scalars, with the complex
coefficient system from `j`. `quotientDirectSumHeckeLocalOperator` acts
there by `h_m ∘ f`, extending `f` by the away-level unit and the
coefficient map to `ℂ`. The asserted identity is

\[
\sum_{i=0}^{2(n-1)} (-1)^i \operatorname{tr}_{\mathbf C}(h_m\circ f\mid M^i)
= (-1)^{n-1} e\,j\!\left(\operatorname{tr}_{K}
   (f\mid \pi_{p_0}^{L_p})\right).
\]

Kottwitz's isolation at a fixed level in §1 and Lemma 4.2 is the source of the
trace test. The additional regular-support requirement comes from performing
the density argument in the subalgebra given by the strictly contracting
diagonal double cosets at a split auxiliary place. For the level-one principal
congruence subgroup `I`, a matrix in `I ϖ^ν I` is conjugate to `ϖ^ν k` with
`k ∈ I`. In each characteristic coefficient, the principal minor using
the smallest diagonal valuations has uniquely minimal valuation. The
eigenvalue valuations are therefore exactly the entries of `ν`, which are
pairwise distinct. Iwahori factorization gives closure of these cosets
under convolution in the strictly contracting cone. The Jacquet-module
comparison gives a nonzero eigencharacter of the compression algebra on
the `I`-fixed part of the spherical constituent.

Matsushima's formula and the regular-weight vanishing reduce the trace to a
finite-dimensional middle-degree module. Density on its simple constituents
over the restricted algebra permits a rank-one projector on the selected
isomorphism class in the semisimple quotient. Its positive powers have trace
one on that class. The class fixes the away-from-`w` Hecke module, so `e`
counts its occurrences with their automorphic multiplicities. Away from the
auxiliary prime and the finitely many bad primes, the local fixed space of
the common component is a spherical line. On this line `f` acts by the
spherical trace. The finite set can be chosen for the level and the single
element `h_1`, whose local unit factors persist under all positive powers.

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), 653–665. §1, printed
  pp. 654–657, for the division data, Matsushima's formula, Hecke isolation
  and normalization of the weight. The regular-weight remark is on p. 658,
  Lemma 4.2 on pp. 660–661, level purity in §5 on p. 661, and degree
  separation in §6, (6.1), on p. 664. Registered
  `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
  [Original article, printed p. 661](https://www.cmat.edu.uy/~lessa/rotation/bibliography/Inventiones_Mathematicae-Vol_108.pdf#page=647).
- P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980),
  137–252. Corollaire 3.3.6, printed p. 206, gives purity with lisse
  coefficients. Registered `deligne-1980-weil-ii`, SHA-256
  `99d3c62a83fd9fb41af17d165e4a63d7120a7edf3c5c4a409fa50f2e64b1cd20`.
  [Original article, printed p. 206](https://publications.ias.edu/sites/default/files/Number40.pdf#page=70).
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed. (2000), VII.5.1–5.2, printed
  pp. 147–148, for the compact quotient and Matsushima's formula. Registered
  `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
- D. A. Vogan, Jr. and G. J. Zuckerman, *Unitary representations with non-zero
  cohomology*, Compos. Math. 53 (1984), 51–90. Theorems 5.5–5.6, printed
  pp. 74–75, give the cohomology formula used for concentration in degree
  `n − 1`. Registered `vogan-zuckerman-1984-unitary-nonzero-cohomology`,
  SHA-256 `ccaaf5ad243ccb85d3db629ff7677ca5b80b7e2d71e502d21fa1b773863b78a4`.
- W. Casselman, *Introduction to the theory of admissible representations
  of p-adic reductive groups*, draft of 1 May 1995. Proposition 2.2.4,
  printed pp. 24–25, treats the simple fixed-vector Hecke module.
  Theorems 3.3.1 and 3.3.3, p. 35, give admissibility of the Jacquet module
  and the surjection from fixed vectors. Proposition 4.1.4 and Lemma 4.1.5,
  pp. 38–39, give the compression comparison and the product of contracting
  double cosets. Registered `casselman-1995-admissible-representations`,
  SHA-256 `78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`.
- J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
  de base stable*, Duke Math. J. 61 (1990), 519–530, §2, printed pp. 520–521,
  for the use of strictly positive cocharacters and their associated
  regular conjugacy support. Registered `labesse-1990-fonctions-elementaires`,
  SHA-256 `ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
