# Shared local models outside a uniform finite set

Fix a genuine irreducible discrete subspace $V$ for the number field cover with injective coefficient character and finite invariant measure. At a finite place $v$, say that $X$ shares a model with $V$ if a single admissible irreducible representation of the twisted cover is isotypic in both subspaces. The splitting topology must agree with the topology of the original local cover through the specified equivalence. Isotypy here means nonzero occurrence and density of the sum of intertwiner images, as in `IsKPL2RightTranslationIsotypic`.

`KPCommonSphericalModelsStatement` asserts that for all but finitely many $v$, every such $X$ has an admissible irreducible isotypic model on the original local cover whose vectors fixed by the lifted level form a line. The level is compact and open there. The exceptional set can be chosen before $X$, and $X$ itself need not be irreducible. This quantifier order allows one set of test places for a whole family sharing the prescribed outside components.

The assertion combines almost everywhere nonvanishing for $V$ from `KPDiscreteSphericalComponentStatement` with the upper bound in `KPDiscreteSphericalLineStatement` for its genuine components. The same local representation acts in $X$, so its fixed line can be transported back through the local equivalence.
