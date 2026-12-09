# Finite-place normalization data for the block swap of a cuspidal pair

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.1, printed p. 607: the normalized operator is
`N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`, where `M(σ, π, s)` is taken for the Haar
measure self-dual for `ψ` and `r(σ, π, s)` is the product, over the inversions `(i, j)`
of `σ`, of `L(s_i − s_j, π_i × π̃_j) / (L(1 + s_i − s_j, π_i × π̃_j) ε(s_i − s_j, π_i × π̃_j, ψ))`.
The Library's form of this normalization is `IsNormalizedPresentation` (module
`Langlands.Representation.NormalizedIntertwining.Normalized`), with the pair factors of
`IsInversionPairFactors` and the numerator and denominator `normalizingNumerator`,
`normalizingDenominator` (module
`Langlands.Representation.NormalizedIntertwining.NormalizingFactor`).

The global part specializes this to the two-block swap of a pair of cuspidal
representations `Π` of `GL_(r+1)` and `Π'` of `GL_(t+1)` over a number field, at a
finite place `v`. The second block is a local component of the contragredient of `Π'`,
so the pair factor of the single inversion is the Rankin–Selberg factor of
`(Π_v, Π'_v)`. The local factors are those of a `FinitePairFactorChoice` (module `Langlands.Global.Factors.CuspidalPairFactorData`).

## Definitions

`IsNormalizedPresentationWith F ψ ν σ π L e P₀ P` is the body of
`IsNormalizedPresentation F ψ ν σ π P` with its three witnesses fixed: `L`, `e` are pair
factors of `inv(σ)` (`IsInversionPairFactors`), `P₀` presents `M(σ, π, ·)` for the
self-dual measure `ν` (`IsSelfDualUnnormalizedPresentation`), and for every `s`

`(normalizingNumerator σ L s · P₀.den(χ_s)) • P.num s = (P.den(χ_s) · normalizingDenominator σ L e s) • P₀.num s`.

It is introduced so that the factors `L`, `e` stay visible in statements; it carries no
new mathematics.

## Statements

Local results, for `F : PadicField p` with its canonical topological datum, a unitary
additive character `ψ` and a Haar measure `ν` self-dual for `ψ`:

- `exists_normalizedNumerator_of_pairFactors`: if `L`, `e` are pair factors of `inv(σ)`
  for the blocks `π`, then for every rational family `P₀` some rational family `P`
  satisfies the cleared identity above with these `L`, `e`, `P₀`.
- `IsNormalizedPresentationWith.isNormalizedPresentation`: a presentation with
  specified witnesses satisfies `IsNormalizedPresentation`.
- `exists_isNormalizedPresentationWith`: for pair factors `L`, `e` of `inv(σ)` and a
  presentation `P₀` of `M(σ, π, ·)` for `ν`, some `P` satisfies
  `IsNormalizedPresentationWith F ψ ν σ π L e P₀ P`.
- `twoBlock_isInversionPairFactors`: let `π₀`, `π₁` be smooth representations of
  `GL_(m+1)(F)` and `GL_(n+1)(F)` with carriers in the field universe, and let `A`, `A'`
  be irreducible admissible objects with `π₀ ≅ A` and `π̃₁ ≅ A'` (smooth contragredient).
  If `P` is the Rankin–Selberg pair L-polynomial and `c` the pair epsilon factor of the
  classes of `(A, A')` for `ψ` and `ν`
  (`Correspondence.IsAutomorphicPairLPolynomial`,
  `Correspondence.IsAutomorphicPairEpsilonFactor`), then the constant families
  `fun _ _ => P`, `fun _ _ => c` are pair factors of the swap `τ = (0 1)` for the two
  blocks `Classification.twoBlockFactors π₀ π₁`.
- `twoBlock_exists_normalizedData`: under the same hypotheses, with `π₀` and `π₁`
  irreducible and admissible, there are rational families `P₀`, `Pn` with
  `IsNormalizedPresentationWith F ψ ν τ (twoBlockFactors π₀ π₁) (fun _ _ => P)
  (fun _ _ => c) P₀ Pn`.

Global result `exists_finiteBlockSwapNormalizationData`, in the namespace
`Langlands.Global.GeneralLinearResidual`. Let `F` be a number field, `T` and `T'`
cuspidal operator realizations of `GL_(r+1)` and `GL_(t+1)` with spectral presentations
`P` and `P'`, and `e` a `FinitePairFactorChoice` for `P`, `P'` (and some presentations
`Pd`, `Pd'` on the dual side, which the statement does not use). Let `Dd` be a spectral
presentation of `CuspidalPairEisenstein.dualRealization T'`, the realization of the
full-operator contragredient of `T'`, and let `v` be a finite place at which the local
component of `Dd` is irreducible and admissible. Give `padicField v` its canonical
topology. Then for all smooth representations `π₀`, `π₁` of `GL_(r+1)` and `GL_(t+1)`
of the completion, with carriers in the universe of `F`, together with equivalences
`π₀ ≅ (P.localComponent v)` and `π₁ ≅ (Dd.localComponent v)` of the actual local
actions, there are rational families `P₀`, `Pn` with

`IsNormalizedPresentationWith (padicField v) (e.additive v) ⟨e.measure v, e.measure_spec v⟩ τ (twoBlockFactors π₀ π₁) (fun _ _ => e.lPolynomial v) (fun _ _ => e.epsilon v) P₀ Pn`.

So the pair L-polynomial and epsilon factor of `(Π_v, Π'_v)` chosen in `e` are the pair
factors of the swap, `P₀` presents `M(τ, π, ·)` for the self-dual measure of `e`, and
`Pn` presents the corresponding normalized operator. Since `τ` has the single
inversion `(0, 1)`, only the `(0, 1)` entries of the constant families matter. With
`L v = fun _ _ => e.lPolynomial v` and `ε v = fun _ _ => e.epsilon v`, the hypotheses
`hL`, `hε` of `blockSwapOmittedScalar_eq_localScalarProduct` (module
`Langlands.Global.GeneralLinearResidualBlockSwapLocalScalars`) hold by definition.

The carriers of `π₀`, `π₁` lie in the universe of `F` because the local components'
canonical p-adic objects (`LocalRealization.padicObject`) have carriers there and
`Correspondence.isAutomorphicPairLPolynomial_iff` compares representatives with
carriers in that universe.

## Proof

`exists_normalizedNumerator_of_pairFactors` follows the proof of
`exists_isNormalizedPresentation_of_pairFactors` (module
`Langlands.Representation.NormalizedIntertwining.CocycleRegular`). The normalizing
numerator is nonzero on an open dense set (`isOpen_dense_normalizingNumerator`) and so
is the denominator of `P₀` (`isOpen_dense_regular`). Write
`a = normalizingNumeratorRegularOfPairFactors` and
`b = normalizingDenominatorRegularOfPairFactors`. At a point of the intersection the
product `a · P₀.den` is nonzero, which is the nonvanishing hypothesis of
`RationalFamily.rescale`. The family `P = P₀.rescale a b` has denominator `a · P₀.den`
(the old denominator multiplied by `a`) and numerators `b • P₀.num` (the old numerators
multiplied by `b`). By `RationalFamily.rescale_num`, `RationalFamily.rescale_denAt` and
the evaluation lemmas of `a` and `b`, both sides of the cleared identity equal
`(a(s) · b(s) · P₀.denAt s) • P₀.num s`.
`exists_isNormalizedPresentationWith` combines it with the two hypotheses.

`twoBlock_isInversionPairFactors`: `permutationInversions 2 τ = {(0, 1)}` by `decide`,
so only the pair `(0, 1)` must be checked. Its two clauses are the images of `hP` and
`hc` under `Correspondence.isAutomorphicPairLPolynomial_iff` and
`Correspondence.isAutomorphicPairEpsilonFactor_iff`, applied to the representatives
`π₀` of `A` and the contragredient block of `π₁` of `A'`.

`twoBlock_exists_normalizedData`: `unnormalizedPresentationExistence_proof` gives `P₀`,
since both blocks are irreducible and admissible; `exists_isNormalizedPresentationWith`
then gives `Pn`.

`exists_finiteBlockSwapNormalizationData`: let `A`, `A'` be the canonical p-adic objects
of the local components of `P` and `P'` at `v`. `CuspidalOperatorRealization.isContragredientOf_symm`,
applied to the defining property of `dualRealization T'`
(`cuspidalContragredientExistence`), shows that `T'` is the contragredient of
`dualRealization T'`. `cuspidalContragredientLocalCompatibility` then gives an
equivalence from the local action of `P'` at `v` to the smooth contragredient of that
of `Dd`. Composed with the transport of the smooth contragredient along `π₁ ≅ Dd_v`
(`smoothContragredientEquiv`), it gives `π̃₁ ≅ A'`. The blocks `π₀`, `π₁` are
irreducible by `Clifford.isIrreducible_of_equiv` and admissible by
`isAdmissible_of_injective` along the given equivalences. `twoBlock_exists_normalizedData`,
with `e.lPolynomial_spec v` and `e.epsilon_spec v`, concludes.
