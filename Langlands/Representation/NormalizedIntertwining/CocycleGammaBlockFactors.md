# Gamma factors of a pair as products over square-integrable blocks

Let `F` be a `p`-adic field, `ψ` a unitary additive character and `ν` the
self-dual Haar measure for `ψ`. For irreducible representations `π` of
`GL_{r+1}(F)` and `π'` of `GL_{t+1}(F)`, the gamma factor of the pair
`(π, π̃')` defined through Langlands data (`IsLanglandsPairGammaFactor`) is
the product, over the pairs of blocks `(δ, δ')` of square-integrable Langlands
data of `π` and `π'`, of the block gamma factors of `(δ, δ̃')`
(`IsBlockPairGammaFactor`). This is the multiplicativity of the
Rankin–Selberg gamma factor over the Langlands classification, read off from
the definitions of the Langlands epsilon factor and L-polynomials
(Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions*,
Amer. J. Math. 105 (1983), Theorem (9.5), for the L-factor), together with
the identification of the factors of a square-integrable pair in the module
`CocycleGammaSingleBlock`.

## Declarations

- `rankIso_isIrreducible_iff`, `rankIso_isEssentiallySquareIntegrable_iff`:
  irreducibility and essential square-integrability are invariant under a rank
  isomorphism `RankIso A B`.
- `isLanglandsQuotient_of_equiv`: if a datum `d` presents `π` and `π` is
  equivalent to `π'`, then `d` presents `π'`.
- `rankIso_isPadicRankEpsilonFactor_iff`, `rankIso_isPadicRankLPolynomial_iff`:
  the JPSS epsilon relation and L-polynomial of a pair are invariant under rank
  isomorphisms of both factors.
- `isBlockPairGammaFactor_of_squareIntegrable ψ ν hn ht`: for irreducible
  essentially square-integrable `A`, `D` of positive ranks whose contragredients
  are irreducible and essentially square-integrable, the rational gamma
  expression built from a JPSS epsilon factor `ε` of `(A, D)`, the JPSS
  L-polynomial `P` of `(A, D)` and the JPSS L-polynomial `Pd` of `(Ã, D̃)` for
  `ψ.scale (-1)` is a block gamma factor of `(A, D)`.
- `exists_blockPairGammaFactors ψ ν hπ' d dv e ev a b`: let `d`, `dv`, `e`, `ev`
  be square-integrable Langlands data presenting `π`, `π̃`, `π'`, `π̃'`, with
  bijections `a`, `b` of block indices such that each block of `dv` (resp. `ev`)
  is rank-isomorphic to the contragredient of the matching block of `d` (resp.
  `e`), and let `π'` be admissible. If `G` is the Langlands gamma factor of
  `(π, π̃')`, then there are rational functions `g j k`, each a block gamma
  factor of `(d.blocks j, (e.blocks k)~)`, with `G = ∏ j, ∏ k, g j k`.

## Proofs

- The rank-isomorphism transports reduce to the equivalence invariance of each
  property (`isIrreducible_iff_of_equiv`,
  `isEssentiallySquareIntegrable_iff_of_equiv`, `congr_equiv` of the factor
  relations) after identifying the two ranks.
- `isBlockPairGammaFactor_of_squareIntegrable`: write the ranks as `r + 1`,
  `s + 1`. The module `CocycleGammaSingleBlock` gives Langlands L-polynomials
  of `(A, D)` (for `ψ`) and of `(Ã, D̃)` (for `ψ.scale (-1)` and the negated
  self-dual measure `RankinSelberg.DominantRankTransport.negatedSelfDualHaar`)
  that are also JPSS L-polynomials, hence equal to `P` and `Pd` by uniqueness,
  and turns the JPSS epsilon factor into a Langlands epsilon factor
  (`isLanglandsPairEpsilonFactor_of_squareIntegrable`). These three are the
  ingredients of `IsLanglandsPairGammaFactor`.
- `exists_blockPairGammaFactors`: unfold `G` as the rational gamma expression of
  a Langlands epsilon factor and the Langlands L-polynomials `P` of `(π, π̃')`
  and `Pd` of `(π̃, π')`. Realize `d`, `dv`, `ev` and `e` in the universe `uV`
  by `SquareIntegrableLanglandsDatum.exists_withBlocks_isLanglandsQuotient`
  (for `e` presenting `π'` as `π̃'~`, through the bidual isomorphism of the
  admissible `π'`). The Langlands epsilon factor is a product of JPSS block
  epsilon factors `β j k` over the blocks of `d` and `ev`, and
  `squareIntegrableDataLFactor` writes `P` and `Pd` as products of JPSS block
  L-polynomials `Q j k` of `(d, ev)` and `Qd j' k` of `(dv, e)`. Put
  `g j k` the rational gamma expression of `β j (b k)`, `Q j (b k)` and
  `Qd (a j) k`. Each `g j k` is a block gamma factor by
  `isBlockPairGammaFactor_of_squareIntegrable`, after transporting the
  certificates along the realizations, the rank isomorphisms `a`, `b` and the
  bidual isomorphism of the block `e.blocks k`. The product formula follows from
  `TemperedLFactorGamma.rationalGammaExpression_prod` (applied twice) and reindexing the inner
  products and sums along `b` and the outer product along `a`.
