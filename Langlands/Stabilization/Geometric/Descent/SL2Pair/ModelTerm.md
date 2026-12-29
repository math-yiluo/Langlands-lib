# The quarter turn as a rational descent term

This module puts the explicit centralizer of the first-factor quarter
turn into the rational indexing of Arthur, *A stable trace formula II.
Global descent formulas*, §1, (1.4), (1.5), (1.8), pp. 11–16, and
§2, (2.8). The groups are the split product of two copies of \(SL_2\)
over \(\mathbb Q\) and its centralizer model
\(\operatorname{Res}^{1}_{\mathbb Q(i)/\mathbb Q}\mathbb G_m\times SL_2\).
Both have trivial central data.

For the identity extension, a reductive group representing the full
point centralizer also represents the inverse image of the neutral
centralizer. `TrivialQuotient.exists_descendant` uses uniqueness of
representing objects to produce a global descendant whose inclusion
is the specified morphism. Applied to the explicit model, this gives
`globalModelDescendant` and the following equalities.

* Its inclusion is `modelι ℚ`, and its localization agrees with the
  maps of `modelDescendant` at every place in \(S\).
* The levels induced from the split levels with adelic conjugator
  \(1\) equal `modelLevels` at every place. This follows by evaluating
  the membership condition for induced levels.
* The rational unipotent factor defined by this global descendant is
  `modelShear ℚ`. Injectivity of the inclusion reduces the assertion
  to the prescribed Jordan product.

For \(S\) containing `essentialPlaces ℚ`, `quarterTurnBounded` uses
the quarter turn itself as representative of its rational class. It
is elliptic, bounded outside \(S\), and already in the required levels.

`GlobalDescendant.term_of_slice` takes a slice with the given global
inclusion, centre and semisimple lift. After identifying its projected
tuple with the rational localization it constructs the invariant term.
Connectedness of the full centralizer reduces both normalized component
sums to a single coefficient at the matching unipotent label.

`model_term` applies this construction under the group and Jordan
hypotheses of `SL2Pair`, conjugation compatibility, ordinary germ
transport, the ordinary Jordan basis property and matching of the
shear vector. It identifies the bounded representative, rational
fibre and full descendant coefficient problem. For the chosen model
family \(C\) and shear label \(\alpha\), the two inner values are
\(C.aEll(\alpha)\) and \(C.aEndEll(\alpha)\). These are computations
of a rational term. The equality of an ambient coefficient with the
sum requires the separate coefficient descent argument.
