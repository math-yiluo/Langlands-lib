# Partial Euler products of Arthur's normalizing factors for split `Sp_{2n}` and `SO_{2n+1}`

Module `Langlands.Global.SplitBCPartialNormalizationStatement`, namespace
`Langlands.Global.ClassicalMatrixModel`.

## Mathematical content

Let `K` be a number field, `G = splitBC K b n` the split group `Sp_{2n}` (`b = .sp`) or
`SO_{2n+1}` (`b = .oddSO`) over `K`, `c` cuts of `n` with widths `n_k` and standard Levi
subgroup `M = standardLevi K b n c ≅ GL_{n_1} × ⋯ × GL_{n_r} × G_-`,
`G_- = splitBC K b (n - c.last)` (module `Langlands.Global.SplitBCLeviBlocks`), and `P`, `P'` the
block parabolics `chamberParabolic K b n e`, `chamberParabolic K b n e'` of two chamber weights
of `c` (module `Langlands.Global.SplitBCSameLeviIntertwining`). Let `u` be a finite place and

`π̇ = Π̇_1 ⊗ ⋯ ⊗ Π̇_r ⊗ π̇_-`

an automorphic representation of `M(𝔸_K)`, with cuspidal automorphic representations `Π̇_k` of
the `GL_{n_k}` and an automorphic representation `π̇_-` of `G_-` with a generic global parameter
(module `Langlands.Global.SplitBCGenericParameter`), unramified at every finite place `v ≠ u`.

In the proof of Proposition 2.3.1 of J. Arthur, *The endoscopic classification of
representations: orthogonal and symplectic groups* (AMS Colloquium Publications 61, 2013,
§2.3, p. 85), the global normalizing factor is

> "defined by analytic continuation in λ of a product
> r_{P'|P}(π̇_λ) = ∏_v r_{P'|P}(π̇_{v,λ})",

whose factor at `v` is the canonical normalizing factor (2.3.3) of the localization of `π̇_λ`,
`r_{P'|P}(π_λ) = L(0, π_λ, ρ^∨_{P'|P}) δ(0, π_λ, ρ^∨_{P'|P})^{-1} L(1, π_λ, ρ^∨_{P'|P})^{-1}`.
Arthur uses, for the local factors, additive characters that are the local components of one
global additive character ([T1, (3.3)] in his references). On p. 86 he identifies the global
factor with a quotient of global `L`-functions: products of Rankin–Selberg `L`-functions of the
`Π̇_k` with each other and with the cuspidal summands of the parameter of `π̇_-`, and symmetric
or exterior square `L`-functions of the `Π̇_k`, which have analytic continuation.

This module states that the partial products over the finite places `v ≠ u`, at which every
local factor is the factor of an unramified representation, converge for `Re λ` sufficiently
regular and are meromorphic functions of `λ` on all of `X^*(P) ⊗ ℂ`. The factors at `u` and at
the archimedean places are not part of the statement.

## Definitions

- `leviSatakeParameter b s tm : Fin n → ℂˣ`, for `s : ∀ k : c.ends, Fin (c.width k) → ℂˣ` and
  `tm : Fin (n - c.last) → ℂˣ`: the Satake parameter of an unramified representation of
  `M(K_v)` with Satake parameters `s k` on the blocks and `tm` on `G_-`, as a parameter
  `t ∈ (ℂˣ)^n` of `G`. The coordinate `t i` belongs to the row `torusIndex b n i` of the matrix
  model; through the Levi coordinates `cellEquiv c` (module
  `Langlands.Endoscopy.Classical.SplitBCLeviProof`) this row is a cell `(k, j)` of a block,
  and then `t i = s k j`, or a row `x` of `G_-`, and then `t i = tm x` (rows `x` of `G_-` with
  `x ≥ n - c.last`, and the cells of the dual copies of the blocks, which would give
  `(s k j)⁻¹`, do not occur for `i < n`).
- `coweightMatrix j a`: the diagonal matrix with `a` at the position `j` and `1` elsewhere.
- `blockCoweightPoint v ϖ k j`: the family of blocks in `∏_k' GL_{n_k'}(𝔸_K)` that is `1` except
  at the block `k`, where it is `coweightMatrix j ϖ` placed at the finite place `v`
  (`GeneralLinearCuspidalData.placeInclusion`).
- `twistedSatakeParameter b he v ϖ λ t : Fin n → ℂˣ`, for `λ ∈ X^*(P) ⊗ ℂ`
  (`ComplexCharacterParameter K (chamberParabolic K b n e)`), a unit `ϖ` of `K_v` and
  `t ∈ (ℂˣ)^n`: the coordinates `t i` in a cell `(k, j)` of a block are multiplied by
  `parameterCharacter λ (chamberLeviPoint he (blockCoweightPoint v ϖ k j, 1))`, the value of
  the Library's character `m ↦ m^λ = exp ⟨λ, H_P(m)⟩` (module
  `Langlands.Global.AdelicComplexParameters`) at the image of the block point in `P(𝔸_K)`
  (`chamberLeviPoint`, module `Langlands.Global.SplitBCInducedSlice`); the coordinates of `G_-`
  are unchanged. For `λ` the character `m ↦ ∏_k |det m_k|^{λ_k}` and a uniformizer `ϖ` this
  factor is `|ϖ|_v^{λ_k} = q_v^{-λ_k}`, so `twistedSatakeParameter` is the Satake parameter of
  `π_v ⊗ (m ↦ m^λ)` when `t` is that of `π_v`.
- `IsUnramifiedLeviDatum c u D Pi T i hi I e hc Pm s tm`, for data `D` of the cuspidal spectra
  of all `GL_m` (`GeneralLinearCuspidalData`), submodules `Pi k` of the cuspidal spectra of
  the `GL_{c.width k}`, central split torus data `(T, i, hi, I, e, hc)` of `G_-`, a submodule
  `Pm` of `L²` of the positive-central rational quotient of `G_-`, and Satake parameters
  `s v k`, `tm v` at every finite place: every `Pi k` is an irreducible summand
  (`IsIrreducibleSummand`), and at every finite `v ≠ u` each `Pi k` has spherical Hecke
  eigencharacter `generalLinearSatakeCharacter v (s v k)` for `GL_{n_k}(𝒪_v)` and the upper
  triangular Borel subgroup, and `Pm` has spherical Hecke eigencharacter
  `satakeCharacter K b (n - c.last) v (tm v)` for `integralSubgroup` and `placeBorel`
  (`HasSphericalEigencharacter`, module `Langlands.Global.SphericalHeckeEigencharacter`).

## Statements

### `SplitBCPartialNormalizationStatement`

Hypotheses:

- `K`, `b`, `n`, cuts `c`, chamber weights `e`, `e'` of `c` (`he`, `he'`) and parabolic root
  presentations `r`, `r'` of `P`, `P'` with their split tori `hA, hT, hA', hT'`, exactly as in
  `SplitBCIntertwiningInverseStatement` (module
  `Langlands.Global.SplitBCIntertwiningInverseStatement`); they define the regions where `Re λ`
  is sufficiently regular through `ParabolicRootPresentation.IsRegularParameter`;
- a finite place `u`, `D`, `Pi`, torus data `(T, i, hi, I, eT, hc)` of `G_-`, `Pm`, Satake
  parameters `s`, `tm` with `IsUnramifiedLeviDatum c u D Pi T i hi I eT hc Pm s tm`;
- a generic global parameter `Pc` of `Pm` away from `u`
  (`IsGenericGlobalParameter K b (n - c.last) T i hi I eT hc u Pm D rc Nc Pc`);
- uniformizers `ϖ v` (`placeOrd v (ϖ v) = 1`);
- additive characters `ψ v` of `K_v = CompletionPadic.padicField v` that are the local components
  `Langlands.Automorphic.CuspidalWhittaker.localCharacter K v` of the Library's global additive
  character, and conventions `C v` for the local factors with `IsBaseCharacter (ψ v) (C v).ψ`;
- block characters `wt` (they do not affect the factors, which are taken at parameter `0`);
- for every finite `v` and `λ`, Weil–Deligne pairs `pair v λ` with continuity proofs
  `cont v λ`, which at every `v ≠ u` are the block pairs
  (`ArthurNormalization.BlockPairs (BC.level b c)`) of the unramified parameter
  `SplitBC.unramifiedLeviParameter` (module
  `Langlands.Endoscopy.GenericIntertwining.SplitBCUnramifiedParameter`) of the Satake parameter
  `twistedSatakeParameter b he v (ϖ v) λ (leviSatakeParameter b (s v) (tm v))` of `π̇_{v,λ}`.

Conclusion: there are `f, f' : X^*(P) ⊗ ℂ → ℂ` and sets `Df`, `Df'` such that `f` and `f'` are
meromorphic on `X^*(P) ⊗ ℂ` in linear coordinates with domains of holomorphy `Df`, `Df'`
(`IsMeromorphicInCoordinatesOn`, module `Langlands.Analysis.Meromorphic.LinearCoordinates`: open
dense sets on which the functions are holomorphic), and `R` such that

1. for every `λ` with `r.IsRegularParameter hA hT R λ`, the product over the finite places
   `v ≠ u` of `chamberNormalizingFactor (CompletionPadic.padicField v) (C v) he' he wt (pair v λ) (cont v λ)` converges
   unconditionally to `f λ` (`HasProd`);
2. for every `λ` whose transport
   `λ' = weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') λ` to
   `X^*(P') ⊗ ℂ` satisfies `r'.IsRegularParameter hA' hT' R λ'`, the product over the finite
   places `v ≠ u` of `chamberNormalizingFactor (CompletionPadic.padicField v) (C v) he he' wt (pair v λ) (cont v λ)` converges
   unconditionally to `f' λ`.

## Order of the chambers

The forward product uses `he' he` because the parameter supplied here takes
the Satake eigenvalues at **geometric** Frobenius. In `BlockPairs`, the
operation `artinFactorPair` dualizes `geometricPair`
(`Langlands.Endoscopy.Parameter.CommonClosurePair`). With the order `he he'`,
the weight selection in `chamberNormalizingFactor` already selects the
source weights for `ρ^∨_{P'|P}`. Applying this extra dual to geometric
input would invert the desired eigenvalues. Exchanging the chambers first
selects the opposite weights. Their spaces are dual, by the pairing of
opposite root spaces in the dual Lie algebra. For these unramified parameters
this can also be seen directly from the inverse coordinates of the reflected
blocks and the inversion-invariant multiset of the residual group. Dualizing
then gives precisely the eigenvalues for `r_{P'|P}`.

For example, for the upper Borel of `Sp₂` and a twisted torus coordinate
`z = q_v^{-s}`, the opposite weight has eigenvalue `z⁻¹`. The dual in
`artinFactorPair` restores `z`, so the forward Euler quotient is
`(1 - q_v^{-1-s}) / (1 - q_v^{-s})`. The reverse product uses `he he'`.
Multiplication of both local directions is insensitive to this exchange.

## How the Lean statement renders Arthur's product

- **Places.** Only the finite places `v ≠ u` are in the product, where `π̇_v` is unramified and
  the local factors are given by Satake parameters. The factors at `u` and at the archimedean
  places are finitely many and are treated separately in Arthur's argument.
- **The twist by `λ`.** The normalizing factors are taken at parameter `0` and `λ` is carried by
  the Satake parameter (`twistedSatakeParameter`), as in
  `SplitBCUnramifiedNormalizationStatement`. The rational characters of `M` are trivial on
  `G_-`, so only the block coordinates are twisted.
- **Regions of convergence.** `r_{P'|P}(π̇_{v,λ})` contains the local `L`-functions
  `L(⟨λ, α^∨⟩, ·)` for the roots `α` of `N_P ∩ N̄_{P'}`, positive for `P`; their Euler products
  converge when `Re λ` is deep in the chamber of `P`. The factor `r_{P|P'}` contains the roots of
  `N_{P'} ∩ N̄_P`, positive for `P'`, and its product converges when `Re λ'` is deep in the
  chamber of `P'`. On the forward chamber the reverse product may have
  `HasProd` limit zero, which need not equal the continued reverse factor.
  For example in the preceding rank-one case with real `s > 1`, the reverse
  quotient `(q_v^{s-1} - 1)/(q_v^s - 1)` lies between `0` and `1/q_v`.
  Both `f` and `f'` are
  functions of `λ ∈ X^*(P) ⊗ ℂ`, identified with `X^*(P') ⊗ ℂ` by `weylParameter` since `P` and
  `P'` have the same Levi subgroup `M`.
- **Why the statement is true.** With the global additive character the `δ`-factors are `1` at
  every `v` where `ψ_v` and `π̇_v` are unramified and contribute a nonvanishing exponential in `λ`
  at the finitely many other `v ≠ u`. The remaining products are quotients
  `L^S(s, R) / L^S(1+s, R)` for signed linear forms `s` in the determinant
  coordinates of `λ`. Arthur reduces to a maximal Levi on p. 86. For several
  fixed blocks use both copies of each block in (2.3.4). A separating
  `e_k-e_l` contributes `Π̇_k × Π̇_l^∨` at `λ_k-λ_l`, while `e_k+e_l`
  contributes `Π̇_k × Π̇_l` at `λ_k+λ_l`. Reversing a weight dualizes the
  representation and negates the linear form. The residual terms use
  `Π̇_k × Pc_j` at `λ_k` or their duals at `-λ_k`, since the residual
  Satake multiset equals the union of those of the `Pc j` and is invariant
  under inversion. Finally at `2λ_k` use the symmetric square for odd SO
  and exterior square for Sp, again with duals for the opposite signs.
  These Euler products converge absolutely for `Re s` large (Jacquet–Shalika bounds on the
  Satake parameters of cuspidal representations), and they are meromorphic in `s`
  (Jacquet–Piatetski-Shapiro–Shalika and Shahidi for the Rankin–Selberg functions, Shahidi for
  the symmetric and exterior squares). Removing the finitely many local factors at `u` and at the
  archimedean places keeps them meromorphic.
- **Generality.** The statement does not assume that `Pm` is irreducible or comes from
  Lemma 2.3.2, nor that the `Pi k` come from Lemma 2.3.3; it applies to those, with `tm` from
  `IsGenericGlobalParameter` and `s` from `GeneralLinearCuspidalSatakeExistenceStatement`
  (module `Langlands.Global.GeneralLinearCuspidalSatakeExistenceStatement`), which gives Satake
  parameters to a cuspidal summand with `GL_m(𝒪_v)`-fixed vectors such as the output of the
  statement `GeneralLinearSupercuspidalUnramifiedGlobalizationStatement` of Arthur's Lemma 2.3.3.

## Sources

- J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
  groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 85–86: the global normalizing factor
  as the analytic continuation of the product of the local factors, and its expression through
  Rankin–Selberg and symmetric or exterior square `L`-functions.
