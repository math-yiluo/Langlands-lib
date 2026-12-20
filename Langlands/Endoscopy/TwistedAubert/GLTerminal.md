# The terminal quotient of the twisted GL complex

For `X : GLComplex D n`, `X.last k` is degree `k` modulo the incoming
boundaries, with degree zero retained as it is. `X.projection k` is the
canonical intertwiner onto this finite-length object. If `X.Supported B`,
`resolves` proves exactness up to and including this projection for
`k = B.length - 1`. At positive rank an irreducible input has such a
support by the normalized quasicuspidal embedding theorem (`exists_support`).

`signed_class` identifies the class of this quotient with the class given by
the ordinary Aubert operator multiplied by $(-1)^{n-\mathrm{length}(B)}$.
At positive rank the proof uses concentration and the Euler class of the
complex. In rank zero both the set of block shapes and the set of cuts in
degree zero are singletons. The two expansions therefore give the same
induction after Jacquet restriction, with coefficient one.

For irreducible input, the Aubert image is an irreducible class up to sign.
An actual finite-length object cannot have the negative of an irreducible
class. Equality with the positive class implies `irreducible_last` by
composition factors. Consequently every nonzero intertwiner from the
terminal quotient to an irreducible representation is bijective, so its
composite with the projection also gives a resolution (`resolves_comp`).

This is a derived step in comparing the twisted action of AGIKMS §4.1
with a prescribed extension. It still requires a comparison intertwiner
and the determination of the scalar of the operator.
