# Irreducibility of algebraic coefficient actions after field extension

`AlgebraicRepresentation.pointRepresentation` is the actual action on
the scalar extension of the coefficient space by the points over a
test algebra. Its representation matrices in a scalar-extended basis
commute with changing the coefficient field by naturality.

Let `W` be finite-dimensional over `k`. For an irreducible `S`-point action
with `S` algebraically closed, the action operators generate the full
endomorphism algebra by Burnside's theorem in
`IrreducibleRepresentationSpan`. Along a `k`-algebra embedding `S → T`
into a field, the entries of each matrix unit remain zero and one.
Naturality therefore puts every matrix unit in the algebra spanned by
the `T`-point action. These units span the full endomorphism algebra,
giving irreducibility. For algebraically closed `T`, an embedding of the
algebraic closure of `k` into `T` gives the absolute-irreducibility
corollary.
