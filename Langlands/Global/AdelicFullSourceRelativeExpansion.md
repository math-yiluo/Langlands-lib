# Continued relative series of the full-source Bruhat cells

## Statement

Fix a standard parabolic family `fam` of `G` whose relative Weyl group is finite
(a `Fintype` instance), standard indices `I` (inducing) and `J` (target), standard
Bruhat constant-term data `b` for this pair, a subgroup `K` of `G(𝔸)` with
`hKI : IsIwasawaCompact (fam.p I) K` and
`hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K` (so `K` is compact
and Iwasawa for the parabolic of `I` and for the minimal parabolic), a matrix
representation `rho`, and smoothness `hsmooth` of `G` of some relative dimension
`d`. Regularity of parameters refers to the
standard root presentation `fam.rootPresentation I` of the inducing parabolic.
`FullSourceRelativeExpansionStatement` has the following hypotheses.

- Three Library statements: `IntertwiningSquareIntegrableExpansionStatement`,
  `EisensteinImaginaryContinuationStatement` and
  `EisensteinUniformTemperednessStatement`.
- `K` is maximal compact in `G(𝔸)`, with maximal compact trace on every standard
  Levi; `rho` is a closed embedding.
- `φ` is a square-integrable inducing form on the inducing parabolic.
- `E` is a continuation of the Eisenstein series of `φ`: for each `g` the function
  `λ ↦ E λ g` is meromorphic in linear coordinates with one domain of holomorphy
  `DE` containing every imaginary parameter, and `E λ` is the Eisenstein series of
  `φ` for all sufficiently regular `λ`.

The conclusion gives finitely many indices `q`, each with a Bruhat cell `cell q`
of full source intersection, a function `ψ q`, a scalar coefficient `c q`, a
family `S q` of functions on `G(𝔸)`, and one set `D` of parameters, such that:

1. `D ⊆ DE`, `D` contains every imaginary parameter, and `D` is open and dense in
   linear coordinates;
2. every `c q` and every `λ ↦ S q λ g` is meromorphic in linear coordinates with
   domain of holomorphy `D`;
3. there is `R` such that for every `λ` regular with constant `R`, each `S q λ` is
   the relative Eisenstein series of `ψ q` from the target intersection of
   `cell q` to the parabolic of `J` at the transported parameter
   `b.transportedParameter (cell q) λ`, and

   \[
   C_J(E_\lambda) - \sum_q c_q(\lambda)\,S_{q,\lambda}
     \;=\; \sum_{w \text{ proper}} \texttt{b.summand}\ w\ \varphi\ \lambda ,
   \]

   the sum over the cells whose source intersection is a proper subparabolic;
4. for every real linear coordinate system `e` on the real parameters, compact set
   `C` of coordinates, Siegel algebraic setup `T₀ ⟶ T`, threshold `t` and compact
   `Ω ⊆ G(𝔸)`, there are `m`, `B` with
   \[
   \|S_q(i\,e(x))(z\,aG(a)\,w)\| \;\le\; B\,\sqrt{\mathrm{siegelModulus}(a)}\;
     \sigma(z\,aG(a)\,w)^m
   \]
   for all `q`, `x ∈ C`, `z` in the canonical positive split centre, `a` in the
   weak simple-root chamber of threshold `t` and `w ∈ Ω`. Here `aG` is the
   positive map of the Siegel setup, `siegelModulus a` is the Siegel modulus at the
   positive torus point `a` (so the factor depends on `a`), and `σ` is the
   logarithmic height `adelicLogHeight` of `rho`.

These are the full-source data assumed by `StandardWeakRemainderAssemblyStatement`.

## Proof

For each full-source cell, `fullSourceIntertwiningExpansion` expands the
normalized intertwining value in finitely many square-integrable inducing forms
on the target intersection, with coefficients meromorphic with a domain of
holomorphy containing the imaginary parameters. For each such form,
`intrinsicRelativeEisenstein` gives the continued relative series in the
parameters of the target intersection, with its regular agreement, summability
and uniform Siegel bound. The continuation is pulled back along the parameter
transport of the cell, which is bijective (`transportedParameter_bijective`), by
`surjectiveMeromorphicParameterPullback`. The set `D` is the intersection of `DE`
with the finitely many domains of the coefficients and of the pulled-back
continuations; it is open and dense in coordinates
(`isOpenDenseInCoordinates_iInter_of_finite`) and contains the imaginary
parameters because the transport maps imaginary parameters to imaginary ones.

`bruhatIntrinsicRegularity` shows that a sufficiently regular `λ` has a
transported parameter that is regular for the Levi, for every cell, so the
continuations equal their summable defining series there. By linearity of these
series, the full-source Bruhat summand is the sum of the coefficients times the
relative series (`summand_eq_sum_relative`). The standard Bruhat constant-term
formula `standardBruhatConstantTerm` writes the constant term of the Eisenstein
series as the sum of all cells; subtracting the full-source cells leaves the
proper-source cells (conclusion 3). The finitely many Siegel bounds are combined
into one constant and one degree (`exists_common_siegelBound`) (conclusion 4).

## Source

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107,
§4.1, pp. 16–17: the formula (4.2) for the constant term, the sum (4.3) over
`W(P, Q)` of the series `E^Q_{Q_s}(·, M(s, λ)φ, sλ)`, holomorphic near the
imaginary axis, and the remainder before (4.4); Proposition 4.1, §4.2, p. 17, for
the uniform bound. This file proves none of the three Library statements it takes
as hypotheses.
