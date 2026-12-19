# Equivalence at each positive rank

`localWDClassStatement` proves `LocalWDClassStatement` from
`LocalWeilDeligne`. The convention is that of the geometric pair in that
module, for the local L-classes of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, arXiv:2410.13504v3, §1.5 p. 19 and Appendix F.4 pp. 206–207. The
coordinate equivalence is derived here from the two class constructions.

`localWDClass_injective` in `LocalWDInjection` extends the orbit of a pair
isomorphism and of its inverse to the zero column. Their values there give
simultaneous conjugacy. `localWDClass_surjective` in `LocalWDSurjection`
constructs the preimage by lifting the special blocks and transporting the
result to matrix coordinates. These prove bijectivity of the specified map.
`localWDEquiv` uses `Equiv.ofBijective`, so its forward function is
definitionally `localWDClass` and its inverse chooses the unique preimage
class. The field universe and the parameter carrier universe are independent.
The equivalence uses the original geometric pair. Any dualization in a
comparison of local factors is a further operation.
