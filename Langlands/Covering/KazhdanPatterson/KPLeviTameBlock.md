# Spherical lines of genuine discrete blocks

For a trace cover and a tame finite place, `KPTraceCoverData.TameLeviLine`
records an irreducible admissible representation of the local twisted
cover, a one-dimensional space of integral fixed vectors, a nonzero vector
$x$ in it and the unramified genuine character of the full local centre.
`IsTameLeviLine` relates this data to a subspace of the automorphic
quotient by requiring the local isotypic relation and a nonzero vector in
the subspace fixed by the local level.

For a genuine discrete summand with such a fixed vector,
`exists_tameLeviLine` uses `exists_tameTraceModel` and transfers
nonvanishing of integral invariants to the irreducible local model. This
gives the dimension and the choice of $x$. Admissible Schur theory gives
the central character. Evaluating it on $x$ proves the restriction to the
covering kernel by `kpTraceIsotypic` and triviality on the integral centre
by fixedness. `eventually_tameLeviLine` applies `eventually_tameFixed`
to make this construction outside a finite set.

`TameLeviLine.model` uses these characters in the tame spherical model for
a chosen uniformizer. For any functional $L$ with $L(x)=1$,
`TameLeviLine.coefficient` evaluates $L(\tau(g)x)$.
`TameLeviLine.hasKPLeviBlockCoefficient` shows that this function has the
same compact means as a normalized lattice function for the global
summand's `tameParameter`, assuming a bicontinuous identification of the
two presentations of the completion and standard generation for the
uniformizer. The isotypic relation gives the equality of that parameter
with the one read on the local spherical line by
`kpLocalSphericalParameter_eq`. Transport of the completion topology
then allows application of `hasKPLeviBlockCoefficient_of_standardParameter`.
The line construction and comparison do not require a coprimality
condition on the degree of the local centre.
