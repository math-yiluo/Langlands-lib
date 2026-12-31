# Direct sums of tempered twisted representations

`TemperedOmega.directSum` combines two tempered twisted representations
of the same group without increasing their universe. The graph argument
in `SplitWeight` applies it to the two imaginary twists defined in
`TemperedOmegaTwist`.

For the sum, take the product of the two vector spaces and act diagonally,
including for the twisting operator. Intersect the two stabilizers for
smoothness. The first inclusion and second projection give the short exact
sequence used for admissibility and finite length. The orthogonal sum of the
invariant positive forms is positive definite because a nonzero pair has a
nonzero component. The diagonal twisting operator preserves this form.

To test temperedness, start with a surjection from a subrepresentation to an
irreducible representation. Admissible unitary semisimplicity lets one extend
this surjection to the whole sum. The restriction to the first summand is
surjective or zero by irreducibility. In the second case the restriction to
the other summand is surjective. Thus one of the original temperedness
hypotheses applies.
