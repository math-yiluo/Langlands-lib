# Values on the transformed Cartan and directional derivatives

This is a calculus step in applying the simple-wall comparison to the
cuspidal germ argument of Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3),
pp. 122–123. It supplies the last input of `Cayley.Wall.word` in the case
of a single outside chart with an affine coordinate formula and constant
normalization. All names below are in `Langlands.Endoscopy.GeometricTransfer.Cayley`.

For real normed spaces $V,U$, a linear map $M:V\to U$, functions $F,f$
with complex values on $V,U$ respectively, $y\in U$ and $a\in\mathbb C$,
`Patch F f M y a` says that zero is in the closure of the set of points
where the germs of $F(v)$ and $a f(y+Mv)$ agree. Thus agreement on any
open set accumulating at zero suffices.

For finite-dimensional $V$, `Patch.derivative` assumes $C^n$ regularity
at zero for $F$ and at $y$ for $f$. It identifies the iterated directional
derivative of $F$ along a list of $n$ vectors with $a$ times the $n$th
Fréchet derivative of $f$ at $y$ evaluated on their images by $M$.
`line_at` proves the evaluation formula for a finite order by induction,
differentiating the lower derivative evaluated on a fixed tuple along a
straight line. `line_continuousAt` then proves continuity at that order.
The Library's `lineDerivWord_comp_affine` gives the change of directions
and `lineDerivWord_eventuallyEq` identifies derivatives on the set of
agreement. Taking the two limits along that set proves the identity.

For `L : Wall R H H' P P'` and `F : L.Test`, `Wall.transformed` applies
this to the exponential chart of `F.extend` centered at `L.z t` on the
transformed Cartan. Assume the patch formula for all sufficiently small
positive $t$ with the extension of the orbital class $x$ in a fixed
outside chart, fixed $M,a$, and centers $y(t)$ satisfying $\|y(t)\|\le t$.
Then the values along `L.z` of every ordinary derivative word of `F.extend`
belong to `B.Word x`. Indeed the wall hypotheses place `L.z t` in the
imaginary-regular set, where `F.extend` is smooth in exponential coordinates.
The outside extension is smooth at zero, so for each fixed order it is
of that class at $y(t)$ for all sufficiently small positive $t$. Apply
`Patch.derivative` and the Library's `rhoCoverIteratedDerivative_mul_rhoCoverExp`.
The resulting expression uses one outside derivative, multiplication by
$a$ and eventual equality. The geometric patch formula is a hypothesis.
