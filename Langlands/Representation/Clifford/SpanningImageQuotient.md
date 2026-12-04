# Quotients and scalar actions from translates of an image

Let \(\rho\) be a complex representation of a group \(G\) on \(V\), and let
\(f : W \to V\) be a complex linear map whose \(G\)-translates
\(\rho(g) f(w)\) span \(V\).

`exists_irreducible_quotient_of_spanning_image`: if \(V\) is nonzero and
finitely generated over the group algebra, there is a subrepresentation
with irreducible quotient such that the composite of \(f\) with the
quotient map is nonzero. A nonzero finitely generated module has a maximal
proper submodule by coatomicity of its submodule lattice. The kernel of the
quotient map is invariant, so it cannot contain the image of \(f\) without
containing all translates and hence \(V\).

`comp_ne_zero_of_spanning_image`: any nonzero intertwiner out of \(\rho\)
has nonzero composite with \(f\), for the same reason.

`smul_of_central_of_spanning_image`: if a central element \(z\) acts on
the image of \(f\) by a scalar \(a\), then it acts on all of \(V\) by \(a\).
The eigenspace of \(\rho(z)\) for \(a\) is invariant because \(z\) is
central, and it contains the spanning translates.
