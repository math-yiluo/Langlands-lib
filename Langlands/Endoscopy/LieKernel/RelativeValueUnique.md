# Independence of the relative Lie algebra factor from diagrams

Fix a characteristic-zero nonarchimedean local field, its algebraic closure, connected reductive groups $G,G^*,H$ and an [ordinary context](../LieTrace/OrdinaryGeometry.md) for them. This keeps the endoscopic datum, splittings, inner twist and its cochain fixed. Take two pairs $(Y,X),(Y',X')$ of rational Lie algebra elements, each admitting a diagram through $G^*$.

Assume [`OrdinaryContext.CarriesRoots`](OrdinaryRoots.md). For every root of $H$ the pinned cocharacter isomorphism must carry its coroot to a coroot of $G^*$ and pull the corresponding root of $G^*$ back to the given root of $H$. This makes the reflections agree on the entire cocharacter lattice, including its central directions. The lemma `OrdinaryContext.HasPinnedDualGroups.carriesRoots` gives this compatibility for [pinned dual realizations](../LieTrace/OrdinaryDualGroups.md).

`RelativeValueUniqueStatement` asserts that any two values of `OrdinaryContext.RelativeValue` for this ordered pair of pairs coincide. Both diagrams may vary independently, including the representatives in the quasi-split Lie algebra, the torus identifications and the lifts to the simply connected cover. Each evaluation also has its own auxiliary choices in the splitting and relative invariant pairings.

More precisely, the relative value is
$$
\frac{I(Y,X)}{I(Y',X')}\,III(Y,X;Y',X').
$$
The $a$-data at each diagram are the root values of its quasi-split Lie element, so the arguments of the characters in $\Delta_{II}$ are one. There is no discriminant factor. The assertion concerns this product, with no separate invariance imposed on the individual terms. It asserts uniqueness when values exist. It neither constructs diagrams nor fixes a common scalar for an absolute factor.

This specializes the independence assertion at the beginning of p. 162 in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §2.3, pp. 160–162, to the indicated choice of $a$-data and fixed ordinary context. The diagrams are those of §2.2, pp. 159–160. Uniqueness permits a ratio specified by existence of diagrams in `OrdinaryGeometry` to be computed instead with diagrams adapted to a change of pairing, as in §3.2, p. 164.
