# Constant-term cone approximation for a standard pair with compatible compact

## Statement

Fix a standard parabolic family `fam` of `G` whose relative Weyl group is finite
(a `Fintype` instance), standard indices `I` (inducing) and `J` (target), a
subgroup `K` of `G(𝔸)` with `hKI : IsIwasawaCompact (fam.p I) K` and
`hKJ : IsIwasawaCompact (fam.p J) K` (so `K` is compact and Iwasawa for the
parabolics of `I` and of `J`), a matrix representation `rho`, and smoothness
`hsmooth` of `G` of some relative dimension `d`. Regularity refers to the standard
root presentation of the inducing parabolic.
`StandardConstantTermConeApproximationStatement` has the following hypotheses.

- Six Library statements: `IntertwiningSquareIntegrableExpansionStatement`,
  `EisensteinImaginaryContinuationStatement`,
  `EisensteinUniformTemperednessStatement`,
  `EisensteinJointRootHyperplaneStatement`,
  `AdelicAutomorphicExponentDecompositionStatement` and
  `SquareIntegrableConstantTermExponentSignsStatement`.
- `K` is maximal compact in `G(𝔸)`, with maximal compact trace on every standard
  Levi; `rho` is a closed embedding.
- `φ` is a square-integrable inducing form on the inducing parabolic.
- `E` is a continuation of the Eisenstein series of `φ`: for each `g` the function
  `λ ↦ E λ g` is meromorphic in linear coordinates with one domain of holomorphy
  `DE` containing every imaginary parameter, and `E λ` is the Eisenstein series of
  `φ` for all sufficiently regular `λ`.
- `e` is a real linear coordinate system on the real parameters of the inducing
  parabolic and `C` a compact set of coordinates; `j : T₀ ⟶ T` is part of a Siegel
  algebraic setup; some simple root does not belong to `J` (the target parabolic
  is proper); the aperture `δ` is positive; `t` is a chamber threshold and `Ω` a
  compact subset of `G(𝔸)`.

The conclusion is `HasConstantTermConeApproximation` (module
`AdelicConstantTermConeApproximation`) for the family

\[
x \;\longmapsto\; C_J\bigl(E_{\,i e(x)}\bigr),
\]

the constant term along the parabolic of `J` at the imaginary parameters, with the
Iwasawa height of the parabolic of `J`, the set `C`, the roots `J`, the aperture
`δ`, the threshold `t` and the compact `Ω`. Write `a ↦ aG a` for the positive map
of the Siegel setup, `siegelModulus a` for the Siegel modulus at the positive torus
point `a` and `σ` for the logarithmic height `adelicLogHeight` of `rho`. The
predicate says: there are `ε > 0`, `m`, `B` and a finite family of smooth
coefficients `c_q` and basis functions `Φ_q` with the imaginary shift law for the
Iwasawa height, continuous in the coordinate, such that for every `x ∈ C`, every
`z` in the canonical positive split centre, every `a` in the weak simple-root
chamber of threshold `t` and every `w ∈ Ω`,

\[
\|\Phi_q(x)(z\,aG(a)\,w)\| \;\le\; B\,\sqrt{\mathrm{siegelModulus}(a)}\;
  \sigma(z\,aG(a)\,w)^m ,
\]

and, for every real `R` with `|logNormHom a (j ≫ β)| ≤ R` for all simple roots
`β` and `δ * R ≤ logNormHom a (j ≫ α)` for every simple root `α` not in `J` (the
cone of aperture `δ`),

\[
\Bigl\|C_J\bigl(E_{\,i e(x)}\bigr)(z\,aG(a)\,w)
  - \sum_q c_q(x)\,\Phi_q(x)(z\,aG(a)\,w)\Bigr\|
  \;\le\; B\,\sqrt{\mathrm{siegelModulus}(a)}\;e^{-\varepsilon R}.
\]

The factor `sqrt(siegelModulus a)` depends on the torus point `a`; it plays the
role of Delorme's factor `exp(ρ(X))` in the proof of Lemma 5.1 and is unrelated to
the constant aperture `δ`.

## Proof

The theorem `standardConstantTermConeApproximation` proves the statement for every
`K` that is moreover Iwasawa compact for the minimal standard parabolic
(`hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K`); the statement
itself does not contain this condition.

`standardConstantTermConeApproximation` chooses standard Bruhat constant-term data
for the pair (`nonempty_standardBruhatConstantTermData`).
`fullSourceRelativeExpansion` gives the finite full-source family, its
coefficients and a common domain of holomorphy `D ⊆ DE`, open and dense in
coordinates and containing the imaginary parameters, on which `E` is still
meromorphic; on the regular chamber the constant term minus the finite sum is the
sum of the proper-source cells. `standardWeakRemainderAssembly`, applied with the
threshold `t' = min(t, 1)` and the Siegel bound of the full-source family for
`t'`, gives the shift law, the bounds, the central norm invariance and the cone
shift equations of the remainder. `HasConstantTermConeApproximation.of_coneShift`
then gives the approximation on the chamber of threshold `t`; it requires
`t' ≤ t` and `t' ≤ 1`, and the weak chamber of threshold `t'` contains that of
threshold `t`.

## Sources

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107: the relative Eisenstein series (4.1), the Bruhat sum (4.2) and the weak
  constant term (4.3), §4.1, p. 16; the exponents (4.4) of the constant term minus
  the weak constant term and the uniform bound of Proposition 4.1, p. 17; Lemmas
  5.1, 5.2 and 5.3 with their proofs, §5.1, pp. 18–20. For a standard pair of
  parabolics, a compact subgroup in good position and the six hypotheses above, the
  proposition formalizes the constant-term estimate used in the proof of Lemma 5.3:
  the estimate for the difference of the ordinary and the weak constant term in the
  proof of Lemma 5.1, carried out for Eisenstein series at imaginary parameters as
  in the proof of Lemma 5.3, with the passage to the cone of Lemma 5.2. It is not
  the displayed estimate of Lemma 5.3, which starts from `E_P` itself rather than
  from its constant term along `Q`. The Lean conclusion asserts that some finite
  family with the stated shift law, continuity and Siegel bound approximates the
  ordinary constant term on the cone; it does not identify this family with the
  weak constant term. The formula (4.3) motivates its construction from the
  full-source relative series.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
  series*, in *On Certain L-Functions*, Clay Math. Proc. 13 (2011), (12)–(13),
  Lemma 6 and Corollary 2, pp. 321–323.

This file proves none of the six Library statements it takes as hypotheses; the
sign statement is proved in the Library as `squareIntegrableConstantTermExponentSigns`.
