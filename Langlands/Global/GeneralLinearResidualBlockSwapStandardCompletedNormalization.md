# The completed normalization of the block-swap integral of a cuspidal pair

In §III.1 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
p. 650, the global intertwining operator `M(w, λ)` for the interchange of two cuspidal blocks is
written as `r(w, λ) N(w, λ)`. Here `r` is the normalizing scalar: a quotient of completed
Rankin–Selberg L-functions together with an epsilon factor. `N` is the product of the local
normalized operators. The archimedean factors of `r` come from the archimedean components of the
two cuspidal representations, which are also the representations on which the archimedean
normalized operators act.

The theorem `blockSwapCompletedNormalizedValue_meromorphicEq` of the module
`GeneralLinearResidualBlockSwapCompletedGlobalNormalization` proves this identity for the
interchange of the two blocks of `GL_{r+1} × GL_{t+1}` inside `GL_{r+t+2}`. It takes the
archimedean data as hypotheses: blocks `π i` at the infinite places with block models, normalized
presentations of the archimedean operators, and a completed pair L-function whose archimedean
factor is built from the presentation parameters. It also takes the joint flat factorization of
the section as a hypothesis. This module discharges these hypotheses for the archimedean
components of an actual pair of cuspidal realizations. Only conditions on the spectral
presentations, the finite set `S` and the section `φ` remain.

## Setting

As in `GeneralLinearResidualBlockSwapCompletedGlobalNormalization`: `F` is a number field with
compact adele quotient, and `T`, `T'` are cuspidal realizations of `GL_{r+1}` and `GL_{t+1}`.
`D`, `Dd` are spectral presentations of `T` and of the contragredient realization
`dualRealization T'`. `P₂` is a presentation of `T'` paired with `D` in the partial pair
L-function. `S` is a finite set of finite places, and `e` is a finite pair factor choice for `D`
and `P₂`.

## The completed normalization

`standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ` is

`blockSwapCompletedNormalizedValue M Λ (completedPairEpsilonProduct e S (dR · 0) ((dR · 1)^∨) (dC · 0) ((dC · 1)^∨) aR aC)`.

That is, it is `z ↦ M z / rankOneNormalizingScalar Λ E z`, the quotient `M / r` of MW89 §III.1
on the line. The epsilon factor `E` is the product of the finite epsilon factors of `e` at the
places of `S` and of the archimedean pair epsilon factors of the parameter lists `dR v 0`,
`dC v 0` and the duals `^∨` of `dR v 1`, `dC v 1`, with the units `aR`, `aC`. The duals are taken in
`realParameterSystem` and `complexParameterSystem`.

## Main theorem

`blockSwapCompletedNormalizedValue_meromorphicEq_standard` assumes:

- `D`, `P₂` and `Dd` are unramified outside `S` (`hD`, `hP₂`, `hDd`);
- the local components of `Dd` at the places of `S` are irreducible and admissible (`hI`, `hA`);
- `φ` is a section (`IsSection T T' φ`) that is spherical outside `S` and has finite slice span
  with respect to the finite slices of `D` and `Dd` (`HasFiniteSliceSpan`);
- the local factors of `D` and `Dd` at the places of `S` are admissible, and simple as modules over
  the group algebra of the local group;
- the measures `μS v` are the rectangular measures of `e.measure v` (`hμS`);
- `μ i` are additive Haar measures at the infinite places, and `aR`, `aC` are units at the real
  and complex places.

It concludes that there exist:

- real place parameters `bR v`, `bR' v`, `esR v` of `T`, `dualRealization T'` and `T'`, and
  complex place parameters `bC v`, `bC' v`, `esC v` of the same realizations;
- block models `e₀ i`, `e₁ i` (`IsBlockModel`) of the two blocks of
  `standardPairBlocks bR bR' bC bC' hbC hbC' i` (module
  `GeneralLinearResidualBlockSwapStandardArchimedeanData`) in the place density models of `T` and
  `dualRealization T'`;
- parameter lists `dR`, `dC`;

such that the following holds for every meromorphic `Λ` and every `L`. Suppose that `Λ` is a
completed pair L-function of the pair data of `e` with archimedean factor
`archimedeanPairProduct bR esR bC esC`, and that `L` is a partial pair L-function of `D` and `P₂`
(`IsPartialPairLFunction`). Then the conclusion of `blockSwapCompletedNormalizedValue_meromorphicEq`
holds for the archimedean blocks `π = standardPairBlocks bR bR' bC bC' hbC hbC'`, in the following
form. There are:

- archimedean normalized presentations `P₀ i`, `P i` of the block swap of `π i`, with the
  parameters `standardPlaceParams dR dC i` and the units `aR`, `aC`, and positive constants `κ i`
  relating `μ i` to the self-dual measures;
- finite normalized presentations `Q₀ v`, `Q v` at the places of `S` for the data of `e`, with
  nonzero constants `cf v`;
- a real `a₁` such that all `Q v` and `P i` are regular for `a₁ < Re s`;
- a nonzero constant `κ₀ : ℝ≥0` and a real `σ`.

For every point `g` of `standardCompactPoints F N` there are flat data `(d, f_fin, Λf, f_inf)` and a
function `M : ℂ → ℂ` with:

1. `M` is meromorphic on `ℂ`;
2. for `σ < Re z`, `M z` is the block-swap intertwining integral
   `blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g`;
3. `standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ` agrees as meromorphic germs
   with `z ↦ κ₀ * blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ z g' Λf f_fin f_inf`,
   where `g'` is the image of `g` under `GeneralLinearGroupPoints.adelicHomeomorph F N`.

The archimedean factor `archimedeanPairProduct bR esR bC esC` is built from place parameters of
`T` and `T'`, as in the completed L-function `Λ(s, π × π')` of the Library statement
`CuspidalPairPoleStatement`. The parameters `dR`, `dC` in the epsilon factor are those of the
normalized presentations. The theorem does not relate their epsilon factors to those of `bR`,
`esR`, `bC`, `esC`.

### Proof

- `exists_standardBlockSwapArchimedeanData T T' aR aC` gives the place parameters, the block
  models, the parameter lists `dR`, `dC`, the presentations `P₀ i`, the irreducibility and
  admissibility of the standard pair blocks and of their permutations, and the equality
  `archimedeanPairProduct (dR · 0) ((dR · 1)^∨) (dC · 0) ((dC · 1)^∨) = archimedeanPairProduct bR esR bC esC`.
- `jointBlockSwapFlatFactorization`, applied to the block models, the irreducibility of the
  blocks, the finite slice span of `φ` and the admissibility and simplicity at the places of `S`,
  gives the joint flat factorization statement.
- Rewriting the archimedean factor of `Λ` by the equality above, `Λ` becomes a completed pair
  L-function with the archimedean factor of the presentation parameters.
  `blockSwapCompletedNormalizedValue_meromorphicEq` then gives the conclusion. Its epsilon product
  is the one in `standardBlockSwapCompletedNormalizedValue` by definition.

The proof only chains these results. Elaborating the large dependent statements needs the options
`maxHeartbeats 16000000` and `maxRecDepth 4096` on the theorem.
