# The weak Bruhat constant-term formula for Eisenstein series

`Langlands.Global.eisensteinWeakBruhatConstantTerm` proves
`Langlands.Global.EisensteinWeakBruhatConstantTermStatement`, the formulation of Delorme,
*On the spectral theorem of Langlands*, (4.3), in the module
`Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm`. For a square-integrable induced form
`φ` on a standard parabolic `P_I`, a standard target parabolic `P_J`, minimal Weyl
representatives of the double cosets, a compact `K` with the Iwasawa property for `P_I` and for
the minimal standard parabolic and maximal intersections with the standard Levi subgroups, and a
meromorphic continuation `E` of the Eisenstein series `E(φ, λ)` holomorphic on a domain
containing the imaginary axis, it gives one meromorphic family for each minimal Weyl element
whose source intersection is all of `P_I`. These families agree with the corresponding
summands of the constant-term formula on a regular convergence chamber, are holomorphic on one
common domain containing the imaginary axis, are automorphic on the target parabolic quotient at
imaginary parameters and transform there under the positive split component of `P_J` by the
normalized Weyl character; their sum is the weak constant term of `E λ` along `P_J` at every
imaginary parameter (`IsWeakConstantTerm`).

## Proof

The theorem is the application of `eisensteinWeakBruhatReduction`, the proof of
`EisensteinWeakBruhatReductionStatement` in `Langlands.Global.AdelicEisensteinWeakBruhatReduction`,
to proofs of its four premises:

1. `EisensteinFullSourceBruhatContinuationStatement`, the continuation, imaginary-axis holomorphy
   and automorphy of the full-source summands, proved by
   `eisensteinFullSourceBruhatContinuation` (module
   `Langlands.Global.AdelicEisensteinFullSourceBruhatContinuation`) from the finite intertwining
   expansion of square-integrable induced forms and the imaginary-axis continuation of relative
   Eisenstein series.
2. `EisensteinProperSourceBruhatExponentStatement`, the nonunitary affine exponent expansion of
   the proper-source summands, proved by `eisensteinProperSourceBruhatExponent` (module
   `Langlands.Global.AdelicEisensteinProperSourceBruhatExponentProof`). That proof applies
   `eisensteinProperSourceBruhatExponentReduction` to `automorphicExponentDecomposition.{0}` and
   to `squareIntegrableConstantTermExponentSigns`, the strict sign criterion for the normalized
   exponents of proper constant terms of square-integrable inducing forms.
3. `EisensteinImaginaryConstantTermStatement`, the meromorphy of the constant term of `E` along
   `P_J` and its automorphy at imaginary parameters, proved by `eisensteinImaginaryConstantTerm`
   (module `Langlands.Global.AdelicEisensteinImaginaryConstantTermProof`).
4. `AutomorphicExponentDecompositionStatement.{0}`, the finite exponent decomposition of
   automorphic functions on parabolic quotients, at the universe of the number fields in the
   target, proved by `automorphicExponentDecomposition` (module
   `Langlands.Global.AdelicAutomorphicExponentDecompositionProof`).

The Markdown page of `Langlands.Global.AdelicEisensteinWeakBruhatReduction` describes how the
reduction combines these inputs: the proper-source sum is the difference between the constant
term of `E` and the sum of the continued full-source terms, its exponents have nonzero real part,
and `StandardParabolicFamily.weakBruhatUnitaryAssembly` then identifies the sum of the full-source
terms as the weak constant term on the imaginary axis.

## Sources

* P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
  §4.1, pp. 16–17, (4.1)–(4.4), DOI 10.1016/j.aim.2023.109107. In (4.3) the full-source terms
  are the relative Eisenstein series `E^{P_J}_{Q_s}(M(s, λ)φ, sλ)` from `Q_s` to `P_J`, for `s` in
  `W(P_I, P_J)`. Their final argument is the Weyl transport `sλ` of the inducing parameter, as in
  (4.2) and Lapid (12), and this is the parameter in the target statement. The arXiv version
  arXiv:2006.12893 prints `λ` in place of `sλ` in (4.3).
* E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
  On Certain L-Functions, Clay Math. Proc. 13 (2011), §6, pp. 321–323, Proposition 4, (12),
  (13), Lemma 6, and pp. 329–330, Proposition 6.
