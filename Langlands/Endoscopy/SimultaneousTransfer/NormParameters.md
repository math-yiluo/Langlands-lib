# Pinned parameters for twisted semisimple classes

The [norm coordinates](GeometricNorm.md) use Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.8, pp. 11–12,
I.1.10, pp. 13–14 and I.2.4, p. 35. The following argument establishes
existence of the source parameter and gives a sufficient condition for
finding a rational match.

Over an algebraically closed field, let the adjoint action at $p$ preserve
a Borel pair. Choose $x$ carrying the negative pinned pair to this pair by
conjugacy of Borel pairs. The actions at $x^{-1}p\alpha(x)$ and at the
chosen origin $e$ then preserve the pinned pair. Composing the first
with the inverse of the second shows that
$n=x^{-1}p\alpha(x)e^{-1}$ normalizes both the torus and the Borel.
Simple transitivity of the Weyl action on Borels containing the torus
puts $n$ in its centralizer. This centralizer is the torus. Writing $n$
as the image of $s$ and undoing the conjugation proves
`NormChart.parameter_of_pair`. For `NormData.source_parameter`, base
change of the adjoint action gives the required invariant pair directly
from twisted semisimplicity.

`NormData.Aligns` requires a homomorphism $f$ over the ground field to
intertwine the twists and to carry each geometric $se$ to $\xi(s)e'$.
Under this additional hypothesis, `Aligns.related` uses the image under
$f$ of the source conjugator as target conjugator. Naturality of scalar
extension identifies the resulting point with the base change of $f(p)$.
The hypothesis is restrictive and does not assert the existence of such
a homomorphism for general endoscopic data.

For any rational match to a regular source point, `strong_of_related`
uses its base change as witness to the target's strong regularity relative
to the source. This implication needs no homomorphism.
