# Regrouping the proper terms of the spectral coefficient

Arthur, *A stable trace formula I*, §3, p. 45, (3.12), and §10,
pp. 144–146, (10.21) and Corollary 10.8, use an outside sum for
each proper Levi after removal of the discrete term. The transpose
of induction at a fixed representation can have several occurrences.
The Library definition `spectralCoefficient` takes the outside sum
separately for each occurrence. This module proves a change of order
at the individual representation.

## The two orders

In `GroupedInduction`, let $X_M$ be the row set for $M$ and $C_M$
the outside label set. For $x\in X_M$, $c\in C_M$ write
$p_M(x,c)=d_M(x,c)r_M(x,c)$ for `product`. The expansion is
$$
\sum_M w_M\sum_{c\in C_M}\sum_{x\in X_M} p_M(x,c).
$$
`occurrences` takes the disjoint union of the $X_M$ and assigns the
outside label set $C_M$ to each of its members. `InducingSum.Absolute`
requires summability in the outside variable and summability of
the resulting sums of norms over all occurrences. `joint` restricts
the second estimate to one Levi and obtains summability on the
product. `atLevi` then exchanges the two sums and multiplies by the
Weyl weight. `hasSum` combines the resulting series over the finite
Levi set. These are unconditional sums in $\mathbb C$.

## The ordinary realization

Fix $N$ and $\pi$. `ordinary` uses precisely $M<N$ with weight
$|W_0^M|/|W_0^N|$. A `Branch` consists of a discrete local class
$\rho$, a relative twist $\xi$ and a copy of $\pi$ in the multiset
of constituents. `branches` identifies their disjoint union with
the proper occurrences. The outside label is the Satake family at
the chosen level, before applying the relative twist. Accordingly
the ratio stays inside the occurrence sum and is evaluated at the
parameter of $\xi$. This keeps the twist convention of `OutsideData.term`.

`labels` embeds the spherical fibre of $\rho$ into the full family
space. `discrete` proves equality of the discrete coefficients on
its image and vanishing elsewhere by `LocalLabels.support_coefficient`.
Every represented family satisfies the finite-order hypothesis by
`OutsideData.products`. Consequently the zero value chosen for
`outsideRatio` where finite order fails has no effect.

`spectral` restores the diagonal from `OccurrenceSplit` to the
regrouped proper expansion. `spectral_finite` spells out the
difference formula when the transpose at $\pi$ is finite. In that
case summability of the outside terms on each proper occurrence
suffices. No regularity of $\pi$ or uniqueness of its inducing
occurrence is used.

## Conditional comparison

`Inclusion.mass_eq` and `Inclusion.absolute` transport the estimate
to enlarged occurrence and outside sets by extension by zero.
`compare` uses the diagonal comparison and the proper discrete
comparison of `OccurrenceSplit`, together with an equality in the
grouped order of (10.21), to deduce the general coefficient equality.
The estimate is required only on the ordinary side. The endoscopic
identifications, discrete comparison, convergence estimates and
pointwise expansion (10.21) remain hypotheses.
