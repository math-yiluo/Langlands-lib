# Local transfer away from the boundary of the matched locus

`LocalMatching.Parameters.solutionsOfBoundary` constructs local solutions for
one occurrence of the matching equations. It uses a Hausdorff zero-dimensional
space of common continuous parameters. The set `boundary` is the image of
the frontier of the matched locus in the rational target group. Taking the
frontier **before** applying the parameter map matters because one fiber
may contain both a matched point and a limit outside the matched locus.

This is a derived localization argument for the orbital integrals of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.2.4, pp. 34–35, and the nonarchimedean transfer problem of I.4.11(i),
pp. 95–96, with descent as in I.4.12. The construction assumes
`SliceVariation`, `BoundedNorm`, and `ForwardDescent` covering each
boundary parameter. It does not establish those inputs.

## Proof

1. `compact_lift` covers a compact subset of the target group with open
   images of interiors of compact neighborhoods in the auxiliary group.
   Intersecting the corresponding finite union of compact neighborhoods
   with the preimage of the given set yields a compact lift. For a subset
   of the strong locus the lift maps continuously into the row space.
   `compactRows_of_projected` uses `projectedClass_collision` to identify
   each row met in projection up to central translation and geometric
   conjugation.
2. For a source test, `BoundedNorm.support` gives a compact set $L$ in the
   closure of the matched locus meeting every projected class with a
   nonzero matching sum. Away from `boundary`, choose a clopen parameter
   neighborhood $U$ avoiding the image of the intersection of $L$ with
   the frontier. This image is compact and closed even if the image of
   the entire frontier is not known to be closed.
3. `row_cut` shows that cutting the source by the preimage of $U$ preserves
   the sums on $U$ and makes them zero elsewhere. By `value_projected`,
   the parameter is constant on each projected class. The part of $L$
   above $U$ thus suffices for the cut test. It is compact and contained
   in the matched locus, hence in the strong locus. This proves
   `compact_near`.
4. `germs_of_boundary` applies `transfer_compact` to the cut test and
   `ForwardDescent.solve` at boundary parameters. The resulting germs
   give `existsMatches_of_boundary` by clopen patching. The stable test
   obtained for each source test solves all strong row equations of this
   occurrence, including the zero equations at unmatched rows.
