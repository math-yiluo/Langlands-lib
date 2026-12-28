# Lifted chamber hits and rational action counts

For a twisted rational action described by an `OrbitTable`, form the set
`CompactPoints` of pairs of an orbit index $i$ and a coset in $K/L_i$.
This set omits the kernel multiplicity, which is included in the common
factor $c$ of `CentralizerClassMass`. Summing `OrbitTable.mass` gives
`OrbitTable.card_eq`, the groupoid cardinality $c\,|\mathrm{CompactPoints}|$.

On a system of chamber cells with `ClassLabels`, `LabelledHits` takes each
hit of the truncation with class invariant $-l$ and attaches an element of
its finite label space. The twist group can be in a different universe from
the rational classes, as when the twists come from a cocharacter lattice.
For the common positive half-density $d$ and scalar
$b$, `hitMass_card` writes the mass from `HitTrace` as

$$
 b q^r d\, |\mathrm{LabelledHits}(l)|.
$$

`LiftedOrbits` specifies the action and a projection from the labelled hits
to the compact points whose fibres have cardinality $q^n$. This hypothesis
allows a fibre to meet several ambient cells, as may occur on projection to a
Levi face. `card_hits` counts the domain by summing over the fibres. Thus for
$b=c$ and $q^{r+n}d=1$ the two displayed mass calculations agree, as proved
by `LiftedOrbits.count`. This argument takes the projection and its fibre
sizes as inputs.

Suppose that for every $l$ the groupoid cardinality is also
$\sum_\psi \psi(l)f(\psi)$. Then `trace_of_lifted_orbits` identifies
$f(\psi)$ with `hitTrace` by applying character inversion to the masses
indexed by $l\mapsto -l$. The sign is the same as in the class constraint.
