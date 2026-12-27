# Comparing jumps with a reference invariant integral

This module treats a simple wall coming from a noncompact imaginary root
of a real reductive group with connected real points. It gives an input
to `EllipticFamily.jump_of_words` for the component independence argument
of Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123. The
analytic identity used here is the Library theorem
`Langlands.RealReductive.invariantIntegralJumpIdentity` in
`Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityProof`.
The reference integral argument is a derived estimate.

## Comparison on the two Cartans

`Cayley.Wall` fixes the root, Cartans, Cayley transform, positive
systems, normal direction, Iwasawa coordinates and compatible measures
of the jump identity. For every sufficiently small positive $t$ the
points $s(t)$ and $z(t)$ on the two rho covers lie over the same group
element. The first point lies on just the specified root wall and the
second is imaginary regular. A `Wall.Test` gives a Schwartz function
and a smooth extension of its transformed Cartan integral to the
imaginary regular set. `Trace` specifies a jump as the difference of
two one-sided limits in the **normal** coordinate at each such $t$.

For a test $F$ and a derivative word $w$, write $j(t)$ for this jump and
$f(t)$ for the Cayley-transformed differential expression on the other
Cartan. For a reference test with the empty word write $b(t)$ for the
jump and $g(t)$ for the transformed value. At each point the jump
identity supplies the same scalar for both tests and both words. Thus
`Wall.cross` gives

$$
g(t)j(t)=b(t)f(t).
$$

This does not require regularity of the scalar as the wall point moves.

## Passage to the chamber estimate

Suppose $b$ is bounded and $g$ agrees on a small positive interval with
a smooth germ having a nonzero Taylor coefficient. `RayJet.lower_bound`
uses the first such coefficient to bound $|g(t)|$ below by $ct^n$ with
$c>0$. Hence $b/g$ has at most a finite order pole in the sense needed
for `EllipticFamily.Word.mul`. This proves `Word.cancel`.

Assume the ordinary iterated derivatives on the transformed Cartan
along $z(t)$ have expressions in outside chart derivatives as specified
by `EllipticFamily.Word`. `Cayley.word_twist` proves this for the
transformed word by induction, allowing any additional ordinary
operators on the left. Smoothness on the imaginary regular set lets
one distribute those operators over the two terms of each transformed
derivative. `Wall.word` now applies cancellation to express the original
jump in the same class.

The identification of chamber derivatives with these traces, the
outside chart expressions and the reference test are hypotheses. The
result is for the indicated ordinary group and does not assert a
general twisted jump formula.
