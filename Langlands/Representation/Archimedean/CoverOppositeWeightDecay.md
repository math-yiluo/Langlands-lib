# Decay of the opposite weight in logarithmic coordinates

Conjugation contracts every vector in the contracting subspace. Evaluating
on a finite basis gives one iterate whose norm is at most one half. For a
given displacement choose the least power of that iterate that reduces
its norm below the radius of a local logarithm near the identity. The
logarithm there is bounded. The inverse iterate has at most exponential
norm growth in the number of steps. Minimality bounds the corresponding
dyadic power linearly in the original displacement and gives a polynomial
bound for the original logarithmic coordinate.

Let \(p\) be a finite central cover, \(P\) a minimal parabolic pair, and
\(W\) the Lie space of its opposite nilradical. For \(Y\in W\), the
function `coverOppositeCoordinateWeight` evaluates the determinant weight
pulled back along \(p\) on the compact factor in the compact-first Iwasawa
decomposition of the lifted exponential of \(Y\). Its values lie in
\([0,1]\), and the opposite compression criterion gives its
unique maximum \(1\) at zero. The squared-displacement bound from
`CoverOppositeDisplacement` and the polynomial logarithm estimate give a
power of the weight that absorbs one power of logarithmic coordinate
growth. Raising the inequality to natural powers bounds any polynomial
growth after multiplication by a sufficiently high power of the weight.
The superlevel set at \(1/2\) is closed and bounded in the finite-dimensional
coordinate space, hence compact.

The determinant weight gives a derived estimate on the cover for the
coordinate decay used by Bernstein–Krötz, *Smooth Fréchet Globalizations of
Harish-Chandra Modules*, arXiv:0812.1684v3, Lemma 12.1(ii) and §12.1.4, p. 56.
