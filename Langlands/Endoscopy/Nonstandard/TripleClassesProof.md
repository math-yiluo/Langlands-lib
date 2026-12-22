# Stable regular Lie classes for a nonstandard pair: proof

`Langlands.Endoscopy.Nonstandard.tripleClasses` proves `TripleClassesStatement` from
[TripleClasses](TripleClasses.md). Write $j_*$ for `T.lieMap`, the transport
`toralTransport T.j K` of geometric toral Lie elements along the isogeny `T.j` of a
[`LeviTriple`](Triple.md), and $C_A(X)$ for `stableToralClass A.pin X`. The proof follows
the outline of Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §1.7: first the
torus map identifies the regular, Galois-fixed geometric Weyl orbits; then the rational
stable classes are compared through these orbits.

## The torus map

- `regular_iff`. `exists_matching_lines T.j` gives a bijection $\sigma$ of root labels such
  that the pullback along `T.j` of the root $i$ of $B$ spans the same rational line as the
  root $\sigma(i)$ of $A$ (`MatchesRootLine`).
  `toralTransport_zero_iff` then says that $X$ vanishes on the root $\sigma(i)$ exactly when
  $j_*X$ vanishes on the root $i$. Regularity, nonvanishing on every root, is reindexed
  along $\sigma$.
- `orbit_iff` is `DiagramCartanProof.transport_orbit_iff` for the same root matching.
- `lieMap_changePoint`. For lattice automorphisms $a$ of $X^*(A)$ and $b$ of $X^*(B)$
  intertwined by `T.j` (`DiagramCartanProof.Intertwines`) and an additive map
  $s:K\to K$, the torus map carries `changePoint a s X` to `changePoint b s (j_* X)`. This
  combines `toralTransport_postcomp` (transport commutes with $s$) and
  `DiagramCartanProof.transport_weylPoint` (transport commutes with the lattice maps).
- `lieMap_galois` applies this with the ordinary Galois actions of
  $\gamma\in\operatorname{Aut}(K/F)$ on the two lattices and $s=\gamma$; the intertwining is
  part of `T.galois γ`.
- `fixed_iff`. `DiagramLieParameterProof.isFixedToralClass_iff` writes Galois invariance of
  the full orbit as an equality of orbits for every $\gamma$, with the star action on the
  lattice. `StableToralClassProof.orbit_star` replaces the star action by the ordinary
  Galois action without changing the orbit. Then `orbit_iff` and `lieMap_galois` carry the
  condition for $X$ to the condition for $j_*X$.

These three lemmas are the first three conjuncts of the statement.

## Classes from a comparison of toral points

The structure `TripleClassesProof.ToralComparison A B` bundles a bijection $L$ of geometric
toral points that preserves and reflects regularity, Galois invariance of the full orbit and
equality of full orbits. `ofLeviTriple T` is the one given by $j_*$, and `symm` is the inverse
comparison. For a class $C$, `param C` is a regular parameter $X_C$ with $C=C_A(X_C)$, chosen
from the definition of `RegularStableClass`.

- `nonempty_image`. Suppose $X$ is regular and $C_A(X)$ has a rational point. Then
  `StableToralClassProof.fixed_of_mem` makes the orbit of $X$ Galois-fixed. So $L X$ is regular
  and fixed. The quasi-split clause of `stableToralClassRational` then gives a rational point
  of $C_B(LX)$.
- `classMap hB C` is the class $C_B(L X_C)$ of `RegularStableClass B`, where `hB` is
  quasi-splitness of $B$.
- `classMap_eq_iff`. For $Y\in C$ and $Z\in D$, `classMap hB C = D` holds iff some regular $X$
  has $Y\in C_A(X)$ and $Z\in C_B(LX)$. Forward, take $X=X_C$. Backward,
  `StableToralClassProof.orbit_eq_of_mem` applied to $Y\in C_A(X_C)\cap C_A(X)$ gives equal
  orbits of $X_C$ and $X$, and hence of $LX_C$ and $LX$. Applied to
  $Z\in C_B(LX)\cap C_B(X_D)$ it gives equal orbits of $LX$ and $X_D$.
  `DiagramLieParameterProof.stableToralClass_eq_of_orbit` turns these orbit equalities into
  $C_B(LX_C)=C_B(LX)=C_B(X_D)=D$.
- `classMap_classMap` gives the inverse laws. Rational points of $C$ and of its image
  witness `classMap_eq_iff` for the comparison in the reverse direction, with the parameter
  $LX_C$. `classEquiv` is the resulting bijection; both groups of a `LeviTriple` are
  quasi-split (`T.first`, `T.second`).

## The theorem

For $L=$ `ofLeviTriple T`, the condition `classMap_eq_iff` is `T.Corresponds Y Z`, so
`classEquiv T.first T.second` has the required characterization. For uniqueness let $e$ be
another such bijection. For a class $C$ choose $Y\in C$ and $Z\in e(C)$. The characterization
of $e$ applied to $e(C)=e(C)$ says that $Y$ corresponds to $Z$. Then `classMap_eq_iff` gives
`classMap C = e C`. Every class is nonempty, so these choices exist.
