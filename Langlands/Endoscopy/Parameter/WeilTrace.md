# Recovering Weil constituents from characters

A packet table presents its blocks by an equality of matrix traces. The sign in the co-tempered character identities uses the Jordan–Hölder **multiset** of the infinitesimal parameter. This module derives the passage between these descriptions from the exact Weil representation theory in the Library. The intended application is to the signs in AGIKMS, §4.1 (pp. 80–81) and §5.4 (pp. 102–103).

## Trace on the exact group

For a topological space with group structure $G$ and $g\in G$, `weilClassTrace g` evaluates the character of a finite-dimensional continuous complex representation at $g$. Character invariance under isomorphism makes this well defined. `PositiveTraceForms.trace_eq_add_of_exact` gives additivity on short exact sequences, so `weilExactTrace g` is a homomorphism from the exact Grothendieck group to $\mathbb C$. Applying it to the realization of `coefficients A` recovers the character of $A$ by `realizeExact_seriesSum`.

## Separating irreducible classes

`weilExactTrace_separates` says that an integral combination of continuous irreducible classes vanishes if all evaluations of its realization vanish. Expand the combination over its finite support. Linearity extends the trace equality from elements of $G$ to the group algebra $\mathbb C[G]$. Each representative defines a simple group algebra module. A module equivalence gives an intertwining equivalence by restriction of scalars, so distinct basis elements are nonisomorphic as modules. For each member of the support, `PositiveTraceForms.exists_isotypic_action` gives an algebra element acting as the identity on that member and zero on the others. Its trace on the selected module is the positive dimension. Consequently the selected coefficient must vanish, contradicting membership in the support.

## Trace decompositions

`weilConstituents_of_trace` applies separation to the difference between the coefficient vector of a representation and the sum of the coefficient vectors indexed by a multiset. Equality of counts then gives equality of constituent multisets, even if some terms repeat or the index multiset is empty. `diagonalWeil_constituents_of_trace` applies this to the continuous diagonal restrictions of nonarchimedean Arthur representatives. It needs only the trace equality on the infinitesimal diagonal. Neither argument requires semisimplicity of the original representation.
