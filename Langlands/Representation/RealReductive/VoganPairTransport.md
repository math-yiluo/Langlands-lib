# Reparametrizing the source of derived coinduction

For two maps $i:P\to A$ and $j:Q\to A$ of Harish-Chandra pairs,
`PairTransport i j` gives geometric maps $P\rightleftarrows Q$ inverse on
both the groups and the Lie algebras and commuting with the maps to $A$.
Its `symm` reverses the presentation. This construction comes directly from
the restriction adjunction and the resolution definition in
`Vogan.CohomologicalInduction`. It lets two realizations of the same
polarization use a common derived value.

`PairTransport.derived` starts with a derived value for $j$ on a $Q$-module
$X$ and a $P$-module $Y$ equivalent to $X$ along the forward map. It gives
the same value for $i$ on $Y$, in the same degree. Both inputs live in the
same universe. The universe of the output is independent.

The proof restricts an injective resolution of $X$ along the forward map.
For `injective`, pull the extension problem back along the inverse map,
extend there, and cancel the two composites in the intertwining equations.
The differentials and exactness identities are unchanged. For `adjoint`,
compose the geometric maps and use the commuting equations for the counits.
Every test map for the new source also works for the old one by the inverse
equations, so the original unique factorization suffices. Thus the target
complex and its cohomology remain unchanged. Finally `change_input` uses
the equivalence of $Y$ with the restricted module.
