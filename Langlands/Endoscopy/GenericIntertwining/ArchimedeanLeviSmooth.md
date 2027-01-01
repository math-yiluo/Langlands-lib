# Smooth vectors of the Levi

Comparison under restriction to the zero Levi.

For a parabolic pair $P$ let $L$ be its Levi, $M$ the zero Levi and $H$
the split coordinate. Suppose the Hilbert action $\rho$ of $L$ acts on the
split part by $\exp\xi$. Such a $\xi$ with purely imaginary values exists
for irreducible unitary data by `SmoothModel.Component.exists_splitAction`.
The map `ClassicalForm.LeviSmooth.restriction` is a continuous linear
equivalence between `HilbertSmooth` for $\rho$ on $L$ and for `onZero ρ`
on $M$. It preserves every underlying Hilbert vector (`restriction_val`).
The topology here uses all iterated Lie derivatives.

This is a consequence of the split action description in
`ArchimedeanComponentExponent`, for the normalized induction convention
used in the archimedean realization of AGIKMS (arXiv:2410.13504v3, §1.7).
In the zero Levi picture `restriction_action` recovers the action of $m\in L$
by multiplying the action of its zero Levi component by $\exp\xi(H(m))$.
For $s$ in the inducing subgroup with Levi component $m$,
`restriction_inducing` evaluates the normalized inducing action at $\nu+\xi$
as $\exp((\nu+\rho_P)(H(m)))$ times the original action of $m$ on the
smooth vector. Here $\rho_P$ denotes the half sum in the normalization.

## Proof

`lift_family` treats a continuous family of Hilbert vectors for which each
first orbital derivative is a finite sum of members of the family with
continuously varied arguments. The sum rule produces the same description
for each iterated derivative by induction on words. Their continuity is
exactly the criterion `HilbertSmooth.continuous_iff`. In `transport`, a
continuous linear operator intertwines each exponential path up to a
scalar exponential $\exp(tc)$. The product rule then gives the image of
$d\pi(Y)x+cx$ for the derivative, where $Y$ generates the source path.
This is a single member of the family indexed by smooth source vectors.

By `RealReductiveGroup.exists_generator` the inclusion and the projection
of the zero Levi both send exponential paths to exponential paths.
Restriction uses `transport` with $c=0$. For the inverse, `split_path`
uses continuity and additivity of the split coordinate to show that it
is linear along each path. Thus `SplitAction.action` supplies the required
scalar exponential. Both transports act by the identity in Hilbert space,
which proves that they are inverse. The two action formulas then follow
from `SplitAction.action` and `SplitAction.inducing`.
