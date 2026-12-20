# Coordinate reflections and spin integrals

Write \(D_i\) for `realSpinReflection i`, which negates coordinate \(i\)
and fixes the others. Write \(a(s)\) and \(U(s)\) for the Clifford unit and
the rotation of a spin element.

Suppose \(s,r\) are continuous families in `RealCliffordSpin` on a
preconnected space with a point \(o\) at which both are the identity. If
\(D_iU(s(v))=U(r(v))D_i\), `realSpinUnit_reflection` gives
\[
 a(r(v))=e_i a(s(v)) e_i .
\]
Indeed \(e_i\iota(x)=-\iota(D_i x)e_i\), by checking the coordinate
vectors. This gives the intertwining equation for the unit on the right
with the vector action of \(r(v)\). Its evenness and reversion norm follow
from \(e_i^2=1\). The resulting continuous spin lift and \(r\) agree at
\(o\), so uniqueness of lifts for the spin covering gives the equality.
By `KPTraceCliffordAverage` this changes precisely the coordinates indexed
by subsets containing \(i\) by a factor of \(-1\).

The integral identity `integral_realSpinUnit` follows when for each \(i\)
one can take \(r=s\circ f_i\), with \(f_i\) continuous, measure preserving,
fixing \(o\), and leaving an integrable complex weight \(g\) invariant.
For every real linear functional \(p\) into \(\mathbb C\),
\[
 \int p(a(s(v)))g(v)\,d\mu(v)
 = p(1)\int \operatorname{realSpinTrace}(s(v))g(v)\,d\mu(v).
\]
Expand in the monomial basis. Compactness of the spin group bounds the
continuous coordinate functions, so each term is integrable. For every
nonempty index set \(T\), choosing \(i\in T\) makes its integral equal
to its negative. The surviving empty coordinate is the normalized spin
trace. This calculation provides the reflection step in the reduction of
spin integrals to scalar integrals.
