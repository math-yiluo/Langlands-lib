# Frobenius of a virtual tuple at a Harris trait fixed point

`FixedTuple.traitFrobeniusIso` is the rational automorphism of the abelian
scheme in a trait fixed tuple, with endomorphism `FixedTuple.traitFrobenius`.
It implements the order of composition in Kottwitz, *Points on some Shimura
varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §10, p. 402
and §16, pp. 429–430. Relative Frobenius maps the scheme to its Frobenius
pullback. The isomorphism of translated tuples maps that pullback back
to the scheme.

The base map on the geometric residue field is \(x \mapsto x^{q^m}\),
where \(q\) is the residue cardinality. Writing that
cardinality as a power of its characteristic expresses the base map as
an iterate of absolute Frobenius. Relative Frobenius is an isogeny over
the residue closure, so it has a rational inverse. The isomorphism
of translated tuples is already invertible up to prime-to-\(p\) isogeny.

`FixedTuple.traitFrobenius_commute` proves that this endomorphism commutes
with the rational algebra action. In the localized category, naturality
moves an order element across relative Frobenius to its base change.
The intertwining property of the isomorphism of translated tuples moves
that element across the second arrow. The rationalization functor
preserves the resulting equality, which extends from the order basis
by rational linearity.
