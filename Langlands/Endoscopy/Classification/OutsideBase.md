# Base places in the ordinary comparison

`OutsideBaseStatement` concerns the fields and finite places in `FiniteData`.
Its purpose is to use one indexing of the packet tests throughout the product
comparison in Arthur, §7.4, (7.4.7)–(7.4.16), and Mok, §8.4, (8.4.1)–(8.4.10).
The statement is an internal consequence of the finite data.

* The image of the base field in the field of the simple lifts is exactly the
  fixed field of the specified involution. The ordinary case uses degree one.
  The unitary case uses the quadratic extension and nonidentity conjugation
  in the ambient embedding datum.
* `Base.joint` indexes the distinguished prime by `none` and the auxiliary
  primes by `some`. The primes of every assembly obtained by changing the
  signs lie over the corresponding base primes. The map on base primes is
  injective because the specified primes have unique extensions and the
  primes of the lifts are pairwise distinct.
* `Base.selected` embeds this family into the set of all base places.
  `Base.additional` embeds a finite set of further finite places. Their
  ranges are disjoint exactly when each further place avoids both the
  distinguished prime and the auxiliary family.

This last condition connects the choice in `OutsidePlacesStatement` with the
second decomposition in `OutsideSplittingStatement`. The field and lying-over
claims give the corresponding data for `HeckeSetup`. Construction of the
global group and the comparison of distributions lie outside this statement.
