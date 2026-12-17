# Root valuation strata over two algebraically closed fields: proof

This module proves `GeometricJetsStatement` of
`Langlands.Ngo.DeltaCodimension.GeometricJets` as the theorem `geometricJets`.
The proof uses `CartanExtensionStatement` and `StratumJetsStatement`. The
theorem `geometricJets_of_inputs` takes `CartanExtensionStatement` for the pair
of fields and `StratumJetsStatement` for each of the two fields as hypotheses.
The theorem `geometricJets_of_stratumJets` discharges the first hypothesis by
`cartanExtension` from `Langlands.Ngo.DeltaCodimension.CartanExtensionProof`.
`geometricJets` then discharges the remaining two hypotheses by `stratumJets`
from `Langlands.Ngo.DeltaCodimension.StratumJetsProof`, at the universe of `k`
and at the universe of `K`. The proof follows the outline in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §5.7, pp. 102–104, applied to the
finite-level description of Goresky–Kottwitz–MacPherson, *Codimensions of root
valuation strata*, Theorem 8.2.2(1).

Throughout, `φ : k →+* K` is a homomorphism of algebraically closed fields,
`ℓ = orderOf w` and `n = finrank ℤ X`.

## Rational jets

`truncate_lift` says that truncation recovers a jet from its lift with zero
higher coefficients. `point_comp` says that the scheme point of a jet with
coefficients in `k` does not change when the jet is read in `K` through `φ`:
the two evaluation maps have the same kernel because `φ` is injective.
`exists_point_of_nonempty` is the Nullstellensatz step. A nonempty locally
closed set in the jet space over an algebraically closed field contains a
closed point, because the polynomial ring is a Jacobson ring. A closed point is
a maximal ideal, which is the vanishing ideal of a rational jet.

## The source locus of a twisted basis

`sourceLocus_isLocallyClosed` is the local closedness clause of
`linearCutStatement`. `point_truncate_mem_sourceLocus_iff` says the following.
If every order satisfies `m i < ℓ * N`, then the truncation of `x` lies in
`E.sourceLocus N α m` exactly when `E.expand x` lies in the Cartan stratum.
The proof combines the rational point clause of `linearCutStatement` with the
coefficient formula in the first clause of `cartanRank`. It also uses
`TwistedBasis.expand_mem_weightSpace` for the twisting condition.

## Descent to the quotient

`toralArc_comp_toralAction` says the following for an arc `y` that is twisted
by `w` and `ζ`. Evaluating the Weyl translate `toralAction k P w p` on `y` is
the same as rotating the parameter, `u ↦ ζ u`, after evaluating `p`. Both
sides are algebra maps, so it suffices to check this on the linear functions
`toralLinear k x`. There it is the eigenvalue relation
`ζ ^ j • w (y j) = y j` together with `Local.lieAction_apply`.

So the evaluation of an invariant on `y` is fixed by the rotation. Since `ζ`
is a primitive `ℓ`-th root of unity, `exists_expand_of_rescale` makes it a
series in `t = u ^ ℓ`. `rootStratum_nonempty_of_mem` applies this to the basic
invariants `F.equiv (X i)`. This produces an arc `a` of the quotient. The
identity required in `rootStratum` holds on the polynomial generators, so it
holds on all invariants because `F.equiv` is an isomorphism. Hence
`rootStratum F w ζ m` is nonempty whenever the Cartan stratum is nonempty. The
converse is immediate from the definition of `rootStratum`.

## Comparison of the Cartan strata

`cartanStratum_nonempty_iff` takes a twisted basis `E` over `k` and a twisted
basis `H` over `K` with the same membership test on `K`-jets. These are the
data given by the second clause of `CartanExtensionStatement`. It concludes
that the two Cartan strata are nonempty together. Take a level `N` with
`m i < ℓ * N` for all `i`.

- A point of the stratum over `k` is `E.expand x` by `TwistedBasis.range_expand`.
  Its truncation is a rational jet in `E.sourceLocus`. By `point_comp` it is
  also the image of a `K`-jet, so the membership test gives a `K`-jet in
  `H.sourceLocus` and hence a point of the stratum over `K`.
- A point of the stratum over `K` gives a `K`-jet whose scheme point lies in
  `E.sourceLocus`. This set is locally closed and nonempty, so it has a rational
  jet by `exists_point_of_nonempty`, and that jet gives a point of the stratum
  over `k`.

## The theorem

`geometricJets_of_inputs` first transfers the hypotheses to `K`. Here `φ ζ` is
a primitive `ℓ`-th root of unity, and `GoodCharacteristic` only involves the
characteristic, which `φ` preserves. A twisted basis over `k` exists by
`TwistedBasis.nonempty`, because `lieAction k P w ^ ℓ = 1` and
`finrank k (toralLie k X) = n`. `CartanExtensionStatement` extends this basis
to `K`. Combining the descent with the comparison of Cartan strata gives the
equivalence of nonemptiness.

For the second assertion, suppose the stratum over `k` is nonempty and
`2 * stratumIndex k P w m < N`. `StratumJetsStatement` over `k` applies, and
the truncation of a point of the stratum lies in `jetStratum`. This supplies a
lattice basis `B`, a twisted basis `E` and a twisted polynomial map `g`. The
third clause of `CartanExtensionStatement` gives `H` over `K` with the mapped
polynomial map. The first clause gives equal conductors, so
`stratumIndex k P w m = stratumIndex K P w m`.

`StratumJetsStatement` over `K` then identifies membership of a `K`-arc `a` in
the stratum with membership of its jet in the image of `H.sourceLocus`. By
`jetImagePoints` over `K`, that is the existence of a `K`-jet in
`H.sourceLocus` mapping to the truncation of `a`. By the membership test of
`CartanExtensionStatement`, that is the existence of a `K`-jet whose scheme
point over `k` lies in `E.sourceLocus` and which maps to the same truncation.
By `jetImagePoints` for `φ`, this says that the scheme point of the truncation
of `a` lies in the image of `E.sourceLocus`. `StratumJetsStatement` over `k`
identifies that image with `jetStratum F w ζ m N`.
