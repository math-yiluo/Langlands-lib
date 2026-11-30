# Assembly of the weak constant-term remainder for a standard pair

## Statement

Fix a standard parabolic family `fam` of `G`, standard indices `I` (inducing) and
`J` (target), standard Bruhat constant-term data `b` for this pair, a subgroup `K`
of `G(𝔸)` with `IsIwasawaCompact` (compact, and `P(𝔸) K = G(𝔸)`) for the minimal
parabolic and for the parabolic of `J`, a matrix representation `rho`, smoothness
of `G` of some relative dimension `d`, a root presentation `r` of the inducing
parabolic (with the monomorphism and finiteness instances it requires and with the
split component of `I` and the torus of `r` split) and a homomorphism
`j : T₀ ⟶ T` to the maximal split torus.
`StandardWeakRemainderAssemblyStatement` has the following hypotheses.

- Four Library statements: `AdelicAutomorphicExponentDecompositionStatement`,
  `SquareIntegrableConstantTermExponentSignsStatement`,
  `EisensteinUniformTemperednessStatement` and
  `EisensteinJointRootHyperplaneStatement`.
- `K` is Iwasawa compact for the inducing parabolic, maximal compact in `G(𝔸)`, with
  maximal compact trace on every standard Levi; `rho` is a closed embedding.
- `φ` is a square-integrable inducing form on the inducing parabolic.
- `E` is a continuation of the Eisenstein series of `φ`: a family of functions
  indexed by the complex parameters of the inducing parabolic and a set `D` of
  parameters containing every imaginary parameter, such that for each `g` the
  function `λ ↦ E λ g` is meromorphic in linear coordinates with domain of
  holomorphy `D`, and `E λ` is the Eisenstein series of `φ` for all sufficiently
  regular `λ`.
- `j` is part of a Siegel algebraic setup; the aperture is positive; `e` is a real
  linear coordinate system on the real parameters of the inducing parabolic and
  `C` a compact set of coordinates; `t` is a chamber threshold and `Ω` a compact
  subset of `G(𝔸)`.
- Full-source data: finitely many indices `q`, each with a Bruhat cell `cell q`
  of full source intersection, a function `ψ q`, a scalar coefficient `coeff q`
  and a family `S q` of functions on `G(𝔸)`. Each `coeff q`, and each
  `λ ↦ S q λ g`, is meromorphic in linear coordinates with the same domain of
  holomorphy `D`.
- Regular agreement: there is `R` such that for every `λ` regular with constant
  `R`, each `S q λ` is the relative Eisenstein series of `ψ q` from the target
  intersection of `cell q` to the parabolic of `J` at the transported parameter,
  and

  \[
  C_J(E_\lambda) - \sum_q \mathrm{coeff}_q(\lambda)\, S_{q,\lambda}
    \;=\; \sum_{w \text{ proper}} \texttt{b.summand}\ w\ \varphi\ \lambda ,
  \]

  where \(C_J\) is the constant term along the parabolic of `J` and the right side
  runs over the cells with proper source intersection.
- A uniform Siegel bound for the full-source families: there are `m`, `B` with
  \(\|S_q(i\,e(x))(z a w)\| \le B\,\delta(a)^{1/2}\,\sigma(z a w)^m\) for all `q`,
  `x ∈ C`, `z` in the canonical positive split centre, `a` in the weak chamber of
  threshold `t` and `w ∈ Ω`; here `δ` is the Siegel modulus and `σ` the
  logarithmic height.

Write \(c_q(x) = \mathrm{coeff}_q(i\,e(x))\), \(\Phi_q(x) = S_q(i\,e(x))\) and
\(\mathrm{rem}(x) = C_J(E_{i e(x)}) - \sum_q c_q(x)\Phi_q(x)\). The conclusion gives
`ε > 0`, `m`, `B`, subspaces `V q` of the coordinate space and surjective linear
maps `L q` from `V q` onto the real parameters of the parabolic of `J` such that

1. every `c q` is smooth;
2. \(\Phi_q(x+v) = h_J^{\,iL_q(v)}\,\Phi_q(x)\) for `v ∈ V q`, with \(h_J\) the Iwasawa
   height character of the parabolic of `J`, and `x ↦ Φ q x g` is continuous;
3. the Siegel bound above holds for every `Φ q` with the constants `B`, `m`;
4. for `x ∈ C`, the norm of `rem x` is invariant under left translation by the
   canonical positive split centre;
5. for `x ∈ C`, \(\|\mathrm{rem}(x)(a w)\| \le B\,\delta(a)^{1/2}\sigma(a w)^m\) on
   the same chamber and compact set;
6. for `x ∈ C`, `rem x` satisfies `HasConeShiftEquations` for `J` with the given
   aperture, rate `ε` and order `m`.

These are the hypotheses on the remainder in the Library's cone estimate
(`HasConstantTermConeApproximation.of_coneShift`).

## Proof

`standardWeakRemainderAssembly` proceeds as follows.

- The joint root-hyperplane statement gives the meromorphy of the constant term of
  `E` with domain of holomorphy `D`
  (`isMeromorphicInCoordinatesOn_subgroupConstantTerm`). Subtracting the finite
  expansion gives a family, meromorphic with domain of holomorphy `D`, that agrees
  on the regular chamber with the sum of the proper-source cells.
- `properBruhatInducedShift`, with the exponent decomposition and sign statements,
  gives the cone shift equations of this family at every imaginary parameter, with
  one rate and order (conclusion 6).
- `fullSourceRelativeShift` gives the subspaces `V q`, the maps `L q`, the shift law
  and the continuity (conclusion 2). Smoothness of the coefficients along the
  imaginary axis is `contDiff_comp_imaginaryParameter` (conclusion 1).
- `bruhatSumCentralCovariance` shows that the sum of the proper-source cells
  transforms under the canonical positive split centre by a character of the
  parameter, the same for all cells; by the identity theorem this holds for the
  continued remainder, and the character has modulus one at imaginary parameters
  (conclusion 4).
- The uniform temperedness statement bounds `E` on Siegel sets uniformly for
  `x ∈ C`; `constantTermUniformSiegelBound` transfers this bound to the constant
  term along the parabolic of `J`. `weakRemainderPolynomialBound` combines it with
  the assumed bound of the full-source families and the boundedness of the
  continuous coefficients on `C` (conclusions 3 and 5), and enlarges the exponent
  so that one `m` serves the growth bounds and the order of the shift equations; a
  shift equation of smaller order implies one of larger order by adding zero
  roots (`HasConeShiftEquations.mono_order`).

## Sources

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107: the decomposition (4.2) of the constant term, the weak constant term
  (4.3) and the exponents (4.4) of the remainder, §4.1, pp. 16–17; the uniform
  bound of Proposition 4.1, p. 17; the use of these in the proofs of Lemmas 5.1
  and 5.3, pp. 18–20.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
  series*, in *On Certain L-Functions*, Clay Math. Proc. 13 (2011), (12)–(13),
  Lemma 6 and Corollary 2, pp. 321–323.

This file proves none of the four Library statements it takes as hypotheses; the
sign statement is proved in the Library as `squareIntegrableConstantTermExponentSigns`.
