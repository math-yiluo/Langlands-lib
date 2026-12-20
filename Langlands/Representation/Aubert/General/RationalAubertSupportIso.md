# Comparison with the sharp functor on a rational support

In the support categories of AGIKMS v3, Appendix B, Definition B.2.2
and Theorem B.2.3(1), pp. 157–159, the degree depends on the number of
simple roots of a supporting Levi. In the indexing by removed roots,
`rationalAubertDegree` is the number of all simple relative roots minus
the cardinality of the given subset $I$.

A representative of the association class of $I$ gives the same support
category and degree. For the former use `rationalAubertSupport_associated`.
For the latter `aubertAssociation_card` uses the bijection on roots
induced by a normalizer representative. The general comparison
`StandardComplex.assembledSharpIso` thus applies at $I$ itself.

`rationalAubertIsoSharp` identifies the value of `rationalAubertFunctor`
on any smooth object supported at $I$ with the value of
`canonicalRationalSharpFunctor` there. `rationalAubertIsoSharp_natural`
proves the commutative square for every morphism between two such objects.
`rationalAubertSupportIso` packages these identifications as a natural
isomorphism on the full support category. `rationalAubertIsoTerminal`
exhibits the same target as `canonicalRationalTerminalObject`, the
cokernel of the incoming differential in the indicated degree.
