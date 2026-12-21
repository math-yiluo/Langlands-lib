# The range on finitely many auxiliary stable classes

This extends [finite interpolation](StableInterpolation.md) to all
regular auxiliary points, allowing collisions among the rational orbits
after projection. It uses the auxiliary normalization in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.2.1, pp. 27–28 and I.2.4, pp. 34–35, for the rows of I.4.11, pp. 95–96.
Work in characteristic zero with coherent measures and convergent
orbital integrals as in [Stable](Stable.md).

`Stable.Admissible d` means that the central character $\chi$ is trivial
on the rational central elements $c$ for which $cd$ is geometrically
conjugate to $d$. By `Stable.orbital_ne_zero_iff` this is precisely the
condition for the stable orbital form at $d$ to be nonzero.
`Stable.finite_range` says that a prescribed family of values $b_i$ on
finitely many regular lifts $d_i$ is attained by a single auxiliary
test exactly when
$$
 b_j=\chi(c)^{-1} b_i
 \quad\text{whenever } c d_i \text{ is geometrically conjugate to } d_j.
$$
Neither assertion requires a regular model for any projection downstairs.

## Projected orbits and admissibility

`Auxiliary.sameOrbit q p` means there is a rational twisted conjugation
downstairs from the projection of $q$ to that of $p$. For any such
conjugator $x$, the action through a lift gives
$c(x\cdot q)=p$ for some rational central $c$, by the kernel description.
If $q$ and $p$ occur in the stable sums at $d$ and $e$, respectively,
then $cd$ is geometrically conjugate to $e$. For $d=e$ admissible this
gives $\chi(c)=1$, so [covariance of normalized integrals](StableCovariance.md)
identifies the two contributions for every test.

## A nonvanishing test

Choose a representative $p$ of an admissible class and a
[central character test](CentralBump.md) $f$ with $f(p)=1$. Each
downstairs stabilizer of the projection of $p$ acts on $p$ by a central
translate with trivial character. Thus $f$ has value one on the whole
fiber in the orbit of $p$. The closed subset of the neutral centralizer
quotient where the real part of the restriction of $f$ is nonpositive
has closed projected image by [properness](SemisimpleOrbitProper.md).
This image avoids the projection of $p$. Among the finitely many
rational representatives of interest also exclude the closed projected
orbits distinct from that of $p$.

As in [StablePeak](StablePeak.md), trim $f$ to the nonzero locus of a
second test of value one over the resulting open neighborhood. The real
part of the restriction at $p$ is nonnegative and positive at the identity
coset. Integration gives a strictly positive real part before normalization.
The [discriminant is nonzero](AdjointPower.md), so this contribution
survives normalization. In the stable sum the result is multiplied by
the positive number of representatives whose projections have the same
rational orbit. Representatives in rows unrelated by central translation
all contribute zero. This proves `Stable.class_peak`.

## Finite interpolation

Stable covariance gives the necessary relations, including vanishing
on inadmissible classes. Conversely, take one index from each class for
`Auxiliary.rowSetoid`. At a zero prescribed value use the zero test.
At a nonzero value the relations imply admissibility by cancellation,
so scale the test from `class_peak` to the desired value. Summing these
tests prescribes the selected values independently. Stable covariance
then gives all the remaining values.
