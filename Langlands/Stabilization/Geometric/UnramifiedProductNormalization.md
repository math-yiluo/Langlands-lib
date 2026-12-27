# Normalizing the joint orbital measure on one set

The orbital measure ratio of J. Arthur, *A stable trace formula I.
General expansions*, §1, (1.4), and the product of places in §2,
pp. 30–32, lead to the following internal criterion for the product
normalization in `UnramifiedTensorMeasures`.

Fix a global component, \(V\subseteq S\) with all infinite places in
\(V\), and \(W=S\setminus V\). Choose a lift in the height group at
\(S\) whose restrictions are the given lift in the height group at
\(V\) and the given unrestricted point at \(W\). Take ordinary
centralizer quotient measures for these three lifts. `addedImage`
pushes the last one through conjugation and includes the result in
the disjoint union of components at \(W\).

`jointImage_proportional` proves that the joint image is a positive
finite multiple of the product of the original and added images,
assuming the conjugacy measure statement. The argument first works
inside the product of the two unrestricted component groups.

1. The quotient measures are sigma-finite by regularity and
   sigma-compactness. Measurable embeddings preserve sigma-finiteness
   under the pushforwards used here.
2. The original and joint images in these groups are invariant under
   conjugation. For the joint image, reassemble any pair of
   conjugators and apply central height correction. This gives the
   same action by a conjugator in the height group. The same correction
   at the original places handles the first factor.
3. The product of the two factor measures is conjugacy invariant,
   nonzero, and carried by the same conjugacy class as the joint
   measure. `ConjugacyInvariant.proportional_prod` uses uniqueness
   on this class. Including the two component labels preserves the
   proportionality.

`jointImage_eq_prod` cancels the mass of any set of finite positive
product mass on which the two measures agree. For a regular stable
fibre, `PlaceProjection.Regular.Normalization` asks for aligned lifts,
the two orbital ratios with a common relative ratio, an added image
common to the fibre, and one such mass comparison for each index.
`Normalization.measures` then supplies the full product identity
required by `RegularFibreMeasures`. The choices and the mass
comparisons remain hypotheses.
