# Stable interpolation on an auxiliary Levi

In Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 36–38, the right side of (3.7) is a stable orbital integral near the
specified class. One must also recover the singular values in (3.2′) from
the regular identity. This module gives the classwise argument for a
`TargetLevi` between two auxiliary stable spaces.

`AuxiliaryCentre` consists of `StableFibres` on the auxiliary Levi $Y$,
a parameter $c$ and finite dimensionality of the local test quotient at
$c$. The test space is `Y.tests.Q`, with the stable orbital measures and
auxiliary central character of $Y$. The parameter on its regular indices
is the stable parameter applied after projection downstairs.
`AuxiliaryCentre.common` restricts the neighbourhood filter to points
which are also regular in the ambient auxiliary space.

`distributions_eq` applies `stableOver_eq` with the Jordan parameter and
orbit representatives in `StableFibres`. For the singleton $\{c\}$ this
identifies the stable distributions over $c$ with the annihilator of
tests whose orbital values vanish near $c$. To prove `vanishing_common`,
take a test whose values vanish near $c$ on the common regular locus.
Project it by the indicator of a clopen neighbourhood of $c$ inside
that region. Its values now vanish on the whole common regular locus.
`StableRestriction.eq_of_eval` with `stableSeparation` makes this
projected test zero. The projection preserves the original values near
$c$, which proves vanishing on the full regular germ. Thus the same
annihilator describes both filters. The Shalika projection in these
stable coordinates is a germ on the restricted filter.

`exists_interpolant` splits the surjection from stable tests to the dual
of the singular distribution space by finite dimensional local duality.
Given a linear map $I$ from Levi distributions to ambient distributions,
this gives a linear choice $e(f)$ with $\delta(e(f))=I(\delta)(f)$ on
the entire fibre. On nearby common regular points the values of $e(f)$
are given by $I$ applied to the Shalika projections of the regular
evaluations. `singular_iff` proves the equivalence for any stable test
$u$ by applying the annihilator identity to $u-e(f)$. Using this with
the unprojected weighted integral requires the cancellation in (3.7).
