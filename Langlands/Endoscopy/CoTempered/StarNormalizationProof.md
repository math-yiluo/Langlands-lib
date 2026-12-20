# Scalar comparison for the two residual normalizations

`MainDiagram.starNormalization` proves
[`StarNormalizationStatement`](StarNormalization.md) by specializing two
comparisons to the [parameters of the scalar equation](StarEquation.md).

The two parabolic lifts have the same representative since both represent
`R.w`. Apply [`diagramNormalization`](DiagramNormalizationProof.md) with
the residual representations `associatedArtinRep X.ψ₀` and `X.φπ₀`,
in that order, and the common grade-two parameter `T`. The trace character
is `X.ψE` and the self-dual measure `X.measureE` has underlying measure
`X.μ` by definition. Rewriting both representatives to `R.w` gives

$$
 a(s)=C(s)M_A(s),\qquad b(s)=C(s)M_L(s)
$$

on a punctured neighborhood of zero, with `common`, `mixedA` and `mixedL`
all nonzero there. Here $a$ is the maximal multiplier, $b$ the refined
multiplier and $C$ their common factor.

The optional quadratic Weil lift determines the conjugation used in
[`diagramGamma`](DiagramGammaProof.md). Splitting into the ordinary and
quadratic cases shows that `X.dual` supplies the required GL self-duality
for `weilAction` extended trivially across both special linear factors
(`block_dual`). The same split identifies `conjugateBlock X.lift X.gl`
with `X.conjugateGL` (`conjugate_eq`).

`ResidualMatch` supplies the two residual dualities and the matrix
intertwining the infinitesimal parameters. With these inputs `diagramGamma`
identifies $M_A/M_L$ with `X.ratio` as functions and gives its holomorphic
extension at zero with value
$(-1)^{o_{\mathrm{num}}-o_{\mathrm{den}}}$, where the two orders are
`artinOrder` for `X.numerator` and `X.denominator`. This is `X.orderSign`,
which is nonzero because every integer power of $-1$ is nonzero.
