# A common maximal triple for the particular comparison

`DescentDistinguishedLiftStatement` relates the choice of a lift in
the particular case of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.9.7, pp. 931–932, to the
refinement of VII.5.1, pp. 812–814. It explains how to keep the index
of the removed term fixed while allowing the comparison to vary.

The input `Forward` consists of two consequences of
`ParticularForwardStatement`. Some family member is equivalent to
the given maximal datum, and for every such equivalence the
conclusion `ParticularForward.Lifted` holds. This includes existence
of a torus position and an admissible lift for each section of `K.q`.
The chamber and maximal fibre statements are also explicit inputs.

`Common` requires a single admissible triple `z` before any choice
of section, equivalence witness or comparison. Its family class,
raw lift and multiplicities are recorded by `Over`, `Raw` and `Count`.
For every equivalence witness, the matrix position has coefficient
one and gives `Represents` with trivial dual character. Every section
chooses the same torus representative over that family index.

For comparisons reading the resulting torus labels, `Projects`
identifies the projection of `z` with the unit label and full extension.
For each available profile, `Profiles` characterizes the unit label by
the existence of exactly one row index over the maximal class.
`Projected` tracks that index through the given bijection. Other
triples can share the projected datum. Uniqueness concerns `z` and
leaves the choices of equivalence witness and section unrestricted.
