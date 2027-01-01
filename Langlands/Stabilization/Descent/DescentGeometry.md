# Absolute root lifts for VII.5.2

`DescentGeometry.Row P p T` gives coordinates for comparing two systems of
roots in one ambient twisted group. Here `p` is a pair in the parameter
space of `P` and `T` is a **nonstandard** triple. The order is that of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1, pp. 376–378 and vol. 2, VII.5.2(1), pp. 815–817,
VII.5.9, p. 830. The intended first group `G` is the simply connected
cover of the derived group of $\bar H$, and the second group `B` is
the corresponding cover for $G'_\epsilon$. The index of a summand in
VII.5.2 is separate from `T`. This module defines the identities needed
on root indices. It neither constructs such a row for a summand nor
asserts that arbitrary parameter data carry these identifications.

## The common torus

`source` identifies the original coordinates with the coordinates of a
prenorm model for an inner form of the given twist. `readPair` uses that
equality, so `pair` reads the given `p`. In `Row.Realized`, `point` says
that the image of the geometric torus point `t` is the first coordinate
of `pair`. This makes no assertion about a rational representative.
`raw_mu` and `adjustment` compare the pair before chamber adjustment
with `p` at the same first coordinate. For each Galois element the
quotient of Weyl values, adjusted times inverse raw, belongs to the
centralizer subgroup there.

`index` changes from the geometric root pairing's indices to absolute
roots with descended orbit sums. `twist` transports its permutation
through this equivalence. The simple roots are the image of the chosen
base. `dimension` is the ambient simply connected dimension formula,
counting all absolute roots and the rank. `cartan` evaluates the first
root on the second coroot pushed forward from the simply connected torus.

`twist_root`, `twist_simple` and `gal_simple` use the ambient pinning
convention. In particular `gal_simple` concerns the original Galois
action. The permutation `gal` also incorporates the **raw** Weyl value.
`Acts` tests this on characters by requiring a representative carrying
the torus and inducing that value on the quotient. Evaluating the
corrected root after conjugation gives the original Galois translate
evaluated before conjugation. The corrected action must commute with
the twist and preserve the Cartan integers and the active system.

## Root tests and the change of length

For an absolute root $a$, let $u$ be its descended orbit sum evaluated
at the first coordinate of `pair`, and let $v$ be `dualValue`, namely
`s` evaluated on the sum of the coroot orbit. Write $e$ for `sign`
($-1$ in type 3 and $1$ otherwise) and $d$ for `scale` ($2$ in type 2
and $1$ otherwise). The systems are sets of **lifts**.

| Set | Test | Descended root and coroot |
| --- | --- | --- |
| `first` | $u=e$ | `prePair` for the neutral twisted centralizer |
| `left`, lifting $R(s,t)$ | $u=e,\ v^d=1$ | `prePair` on `Usc` |
| `right`, lifting $R(t,s)$ | $v=e,\ u^d=1$ | `endoPair` on `coinv` |

These are the signed orbit tests in the conventions of
`EndoscopicRoots` and `CentralWeylReduction`. For the change between
the two systems compare Waldspurger, *L'endoscopie tordue n'est pas si
tordue*, 2006 manuscript, §3.3, pp. 26–28, 32, reading the two systems
in the order $\Sigma_2,\Sigma_1$. `Matched` allows the same lift, a
multipliable restriction followed by its double, or the reverse. This
condition is used together with the two membership tests. It avoids
assuming that the two lifts always agree in the nonreduced case.

For each root index `j` of `B`, `ambient j` represents `T.τ j` in
the first system and `partner j` represents `j` in the second.
The two `iff` and two injectivity fields select exactly one index per
twist orbit on each side. `active` records the first test directly.
`scale` requires the multiplier `T.b j` to be the period of the
**first** lift times the doubling factor of the **second** lift.
Restriction to `j` in `Bound.component i` thus reads the multiplier
used by `Bound.scales`. `support i` takes all twist translates of the
first lifts of the simple vertices in this component.

`left_pairing` and `right_pairing` identify the two Cartan pairings.
`left_sum` expands the first against the scaled coroot orbit sum, where
the doubling factor belongs to the first system's coroot. `gal_left`
and `gal_right` require compatibility with the second pinned action
up to twist, and `gal_match` intertwines the two pinned actions by
`T.τ`. These are explicit requirements of `Realized`. Verification
from pinned covers and the map on cocharacters is a separate problem.
