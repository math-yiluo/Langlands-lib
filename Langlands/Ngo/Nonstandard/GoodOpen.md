# Extending a perverse comparison over the good locus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.6 uses the support theorem §7.8.3 to pass from the transverse open to the good locus. The support theorem concerns stable factors on a pointed geometric base. This module gives a criterion for applying intermediate extension on the original base using a family of tests upstairs.

Let $j:U\to X$ be open and let $K,L$ be middle perverse sheaves with isomorphic restrictions. Think of $X$ as the good locus and $U$ as its intersection with the transverse locus. Suppose $p_i:Y_i\to X$ are jointly surjective on points and derived pullback along each $p_i$ preserves the perverse heart. Each $Y_i$ has a nonempty open $r_i:V_i\to Y_i$ mapping into $U$. Assume the following conditions.

* The base $X$ has finite type over a finite field or the algebraic closure of a finite field. The $Y_i$ have finite type over a second field of the same allowed kinds. Both characteristics differ from the coefficient prime.
* The hearts on the $Y_i$ satisfy `LengthInduction`. For each $i$, every simple subquotient of either pullback to $Y_i$ has closed support all of $Y_i$. This last condition on an object is `FullSupportFactors`. Closed support is the closure of the set of points with a nonzero ordinary cohomology stalk in some degree.

Then `iso_on_good_open_of_cover` gives an isomorphism $K\simeq L$. It requires the comparison on $U$ in the perverse heart. The hypotheses leave the choice of cover, preservation of the heart, finite length and support for the particular sheaves to the application.

## Proof

A full support factor survives restriction to any nonempty open because its nonzero locus meets that open. The restriction has both adjoints by `openIntermediate`, hence preserves monomorphisms and epimorphisms. By the simple quotient argument of [Boundary](Boundary.md), neither pullback has a nonzero subquotient killed on $V_i$.

For Noetherian spaces with the middle truncation at zero, `shortExact_restrictHeart` proves exactness of any pullback preserving the heart. The proof uses the characterization of short exact sequences in a heart by distinguished triangles from `WeilConjectures.CategoryTheory.Triangulated.TStructure.ShortExact`. Pullback carries the triangle to a distinguished triangle, with connecting map transported by its shift isomorphism. Apply this to the sequences of a monomorphism with its cokernel and an epimorphism with its kernel.

Consequently subquotients pull back to subquotients. Vanishing of a pullback is equivalent to vanishing in every stalk degree at every point of the image, by `stalkZero_pull_iff` and detection by stalks. Thus vanishing on $U$ implies vanishing after pullback to every $V_i$. Vanishing on every $Y_i$ implies vanishing on $X$ by joint surjectivity. This proves the descent step `noBoundarySubquotients_of_cover`. The single-object consequence `noBoundarySubquotients_of_full_support_cover` applies to each of the two objects independently. Finally `iso_on_good_open` identifies the two objects up to isomorphism using intermediate extension from $U$.
