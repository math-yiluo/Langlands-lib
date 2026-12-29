# Recovering inertia from the exceptional fibres

`splitComponentInertia` proves `SplitComponentInertiaStatement` for the
marked component of the split cameral normalization. The fixed-point
description is that of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §5.4.2 (p. 95).

`SplitComponent.curve` gives a smooth proper integral curve over the
algebraically closed field and a surjective projection to the parameter
curve. The chosen mark belongs to the inverse image of the regular open.
`exceptional_finite` applies the dimension-one complement lemmas on the
marked component to prove finiteness and closedness of the remaining
points. Surjectivity of the projection gives the asserted surjectivity
on the two complements.

At a closed point, `fixed_rational` uses uniqueness of the rational
point with that image. A deck transformation fixing the image preserves
the structure morphism, hence fixes this rational point as a morphism.
`fixed_inl` projects the fixed point to the split cover using `deck_comm`.
The splitting condition on the auxiliary cover makes the translator from
a frame to itself unique. Thus the outer coordinate is the identity.
`stabilizer_eq` expresses the stabilizer as the image of its inverse
image in the Weyl group.

Finally `generated` applies `SplitComponent.inertia_eq`. For each
geometric fixed point, either its projection is regular, in which case
`SplitComponent.torsor` forces the translator to be the identity, or its
underlying point belongs to the exceptional set, giving membership in
the corresponding stabilizer. Conversely every member of one of those
stabilizers fixes a rational point by `fixed_rational`, hence occurs in
the generating set. Substituting `stabilizer_eq` in this supremum proves
the formula, including the case of an empty exceptional set.
