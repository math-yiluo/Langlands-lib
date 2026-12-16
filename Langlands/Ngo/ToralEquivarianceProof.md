# Proof of equivariance of the split cover

`Langlands.Ngo.toralEquivariance` proves `ToralEquivarianceStatement`.
The quotient square on rings commutes by the definition of the restricted
algebra equivalence on invariants. Functoriality of spectrum and extensionality
in the over category give the scheme square. For a left translation the map on
functions uses the inverse Weyl element. Apply `toralAlgebraEquiv_action` to
that inverse, use preservation of inversion under `toralWeylEquiv`, then apply
functoriality again.

To compare discriminants, pass to polynomial functions and reindex the
finite product along the root index equivalence of the isomorphism. The
formula on linear generators and the defining compatibility with roots
identify each factor. Pullback of a principal open under a spectrum map now
gives the regular open downstairs. The quotient square gives the corresponding
pullback upstairs.
