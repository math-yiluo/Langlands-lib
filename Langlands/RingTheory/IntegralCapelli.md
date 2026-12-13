# Integral transfer for Capelli identities

`capelliWord` is the signed sum of products in `capelli_apply` evaluated in
an arbitrary ring. Ring homomorphisms preserve the expression, including
its integer signs. Thus a Capelli identity passes from an algebra over one
field to a subring, then to the image of this subring in an algebra over
another field.

If the image contains a basis, the identity holds in the whole second
algebra. To see this, write the word as a multilinear map separately in
the left multipliers, the right multipliers, and the inputs. In the first
two cases each summand is the ordered product composed with multiplication
maps in each slot. In the last case this follows directly from alternation.
Apply `Module.Basis.ext_multilinear` to each family in turn.

The matrix algebra of size $m$ satisfies the identity with $n>m^2$ slots.
On the standard basis there must be a repeated input, so alternation gives
zero. Consequently any algebra separated by matrix representations of sizes
at most $d$ satisfies the identity with $d^2+1$ slots.
