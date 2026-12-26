# Stable rows near a Levi class

In Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 35–38, the stable analogue of the ordinary Shalika expansion is used
to pass between (3.7) on the common regular locus and values on singular
stable classes. This module gives the local test space argument at a
`GermCentre` of a `SourceSpace` over a nonarchimedean local field of
characteristic zero. The stable source specifies rational representatives
and coherent orbital measures. A regular stable orbital sum has unit
coefficients on that transversal.

`sourceStableTests` is the quotient of the invariant test space by the
common kernel of these sums. `sourceStableValue` evaluates a member of
the annihilator of this kernel on the quotient. `sourceStableRow` is the
regular sum regarded as such a member.

## Restriction of stable rows

Every rational representative in a regular stable sum has the same
parameter as its index. If the index is strongly regular in the ambient
group, each representative is too, by `corresponds_regular`. Consequently
a subspace containing all sufficiently close ordinary evaluations on
the common regular locus contains the stable sums there as well.
`tendsto_sourceStableRow` applies this twice, to the space of distributions
supported over a neighbourhood and to the equisingular subspace. Thus the
ordinary equisingular convergence hypothesis gives its stable counterpart.

For any fixed stable test, `sourceStableRow_germ` represents nearby sums by
their ordinary Shalika projections. These lie over the chosen centre and are
eventually stable by `eventually_stable_germ`, using the finite dimensional
local test quotient at that centre.

## Detection and interpolation

`sourceStableValue_zero_of_germ` takes a representative of a stable test
whose nearby common regular sums vanish. Cut it by a clopen neighbourhood
of the parameter inside the region of vanishing. The cutoff commutes with
the stable sum, so the new test has zero stable sum on the entire common
regular locus. `Equisingular.stable_detect` puts it in the stable kernel.
The difference from the original test vanishes near the centre even on
ordinary regular rows. A stable distribution over the centre annihilates
both terms. With the projection argument in the other direction this proves
`sourceStableValue_ext`, the equivalence of equality of germs of stable
regular sums and equality on every stable distribution over the centre.

For a linear family $I$ taking Levi distributions to ambient distributions,
`exists_source_stable_interpolant` constructs a linear map $e$ to the
stable quotient with $\delta(e(f))=I(\delta)(f)$ on these singular stable
distributions. First split evaluation on the full singular space, using
`exists_localRepresentative` and `sourceRegularNear_vanishing`. Then
compose with the quotient map. The nearby stable sums of $e(f)$ are
$I$ evaluated at the projected stable rows and applied to $f$. Identifying
these values with $I$ at the original rows requires a germ identity for
$I$. The construction is local at one centre.
