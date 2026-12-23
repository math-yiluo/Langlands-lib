# Vanishing of a semi-global endoscopic weighted character

`PlaceVanishingStatement` gives the two reductions in the lemma of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.4.7, p. 1199. Fix a stable tensor of representations of $M'$
whose local components are induced from stable representations elliptic
modulo the centre of $R'(v)$. The local Levis $R'(v)$ need not arise from
a single global Levi. The lemma asserts vanishing if some $R'(v)$ is
nonrelevant. The statement uses the descent and transport hypotheses for
such induction and gives the implication for the transferred evaluations.

## Globally relevant datum

Use the refined local elliptic bottoms and the globally normalized
transfer of `PlaceCharacter`. Assume factorization and compatibility of
constant terms and integrability of the stable products on the height
fibre. At one place, for every upper Levi and every height in the fibre,
assume the elliptic reduction and stable descent of X.4.4(ii), pp. 1193–1195.
`LocalCharacter.NonrelevantInduction` expresses this as a finite expansion
of each transferred stable row in `EllipticBlock.term`, with `Compatible`
including the auxiliary twist comparison, elliptic support and separation
of the characters. The splitting factors use the Euclidean and central
index normalizations in `NonrelevantDescent`. `atHeight` fixes the local
non-invariant row before applying invariantization and stable subtraction.
`tests` extends the upper maps away from the finite support by a chosen
support element. These values never enter the sum. Empty support already
gives zero. The conclusion is `D.endoscopic μ height f = 0`.

## Globally nonrelevant datum

Here one cannot use the product formula for a relevant datum. Following
the reference on p. 1199 to VI.6.6 and VI.6.10, use `LeviSeries` over the
number field, the fixed lifts $j$ of its parameters and the weights
$i_j=i_{M'}(\tilde G,G'(j))$ of `iLevi`. Use finite support in these
lifts and nonzero `barredCentreOrder` for the Levi datum. For each lift,
`AuxiliaryCharacter` takes the transfer satisfying the matching equations,
then the stable constant term on a family $l$ of local Levi spaces. Apply
the tensor of local stable invariant rows at the given height to obtain
$T_{jl}(h)$. The expression to be shown zero is
$$
 \sum_j i_j\sum_l e_{jl}\int T_{jl}(h)\,d\mu(h).
$$
Here $e_{jl}$ is `StableSplitting.factor`, using `descentE`. The single-group
rows are the input of the local twisted trace formula as in X.4.2.
The terms are assumed integrable in the chosen height coordinates.

The second implication uses `Descent.AuxiliaryDescentStatement`, specifically
the regular sum of VI.6.10 (1)–(4), pp. 720–722, and its cancellation,
pp. 723–728 and 741–744. At almost every height `Realizes` identifies the
fixed lifts and the upper families with the indices of a `RegularExpansion`,
allowing omitted zero contributions. It requires agreement of the ambient
datum and splitting factor, a pure tensor of transferred constant terms,
and equality of each induced local entry with the corresponding stable
character on its tensor component. In this application the complex entries
of the induction formula are spectral evaluations. `RegularExpansion.Transfers`
requires the component and character comparisons on the invertible locus
for every intermediate family. This form uses the regular sum directly
at each height. It needs no archimedean approximation of orbital integrals.

The hypotheses do not construct the representations or derive the
induction, transfer and convergence inputs from nonrelevance alone.
