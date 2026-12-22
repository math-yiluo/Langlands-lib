# Central multiplication on the ordinary indices of a stable class

Arthur, *A stable trace formula I. General expansions*, §1, pp. 18–19
and 21, indexes the strongly regular stable forms by sums of ordinary
orbital forms. To use the central translations of *A stable trace
formula III. Proof of the main theorems*, §2, p. 16, one needs to
reindex these sums. `RegularOrbitTranslationStatement` is the geometric
part of that reindexing, before any question of measures.

Let $z$ be a rational central element bounded outside $S$. Given a
strongly regular stable class $\delta$ modulo $Z_S$, the statement
asks for another such class $\delta'$ and a bijection of their finite
sets of ordinary indices taking each underlying set $c$ to $zc$.
The indices use the central character $\zeta$ and the height domain.

## Geometric ingredients

The module proves three preliminary facts.

* `Centre.geometricallyConjugate_mul` uses compatibility of the centre
  with the frame. After base change the central element on one component
  maps to the corresponding central element on the other. It commutes
  with the geometric conjugator, so the same conjugator works for the
  two products.
* `GlobalCentre.stableRelated_translatePoint` applies this fact at every
  place in $S$, commuting the rational central element past the local
  torus factor.
* `GlobalCentre.translatePoint_orbit` proves equality of the image of
  an ordinary orbit modulo $Z_S$ with the orbit through the product.
  Conjugation by any element of the component of the height domain fixes
  the central factor. The same conjugator and torus point therefore give
  witnesses in both directions.

The full statement also requires preservation of the indexing conditions.
The reason to expect this is that a central element of a reductive group
in characteristic zero is semisimple, and commutes with both factors of
the Jordan decomposition. Multiplication changes only the semisimple
factor. It preserves the full centralizer and the translation stabilizers
used for the character condition and for strong regularity modulo $Z$.
Applying inverse multiplication tests saturation of the new family and
injectivity of the index map. The module states the resulting bijection
and does not assume a normalization of orbital integrals.
