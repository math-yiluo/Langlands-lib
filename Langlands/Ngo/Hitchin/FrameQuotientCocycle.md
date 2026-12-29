# Descending the universal Picard torsor from a quotient object

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), presents the Picard stack by changes
of frame. The construction here gives the descent step in reconstructing
a Picard torsor from a quotient object. Fix a field-valued parameter,
a smooth coefficient group and a `RigidifiedRepresentation` of the
framed classes. On a test scheme $T$ over the parameter field, take
an fppf torsor $P$ for the pullback of the marked group and an equivariant
map $a$ to the pullback of the framed group.

For two maps $v,w$ to $P$ over $T$, `quotientScalar` gives the unique
scalar $g(v,w)$ carrying $v$ to $w$, expressed in the original group
using the equivalence of slice categories and the pullback adjunction.
It commutes with restriction and satisfies
$$g(v,v)=1,\qquad g(v,r)=g(w,r)g(v,w).$$
Equivariance gives $g(v,w)\cdot a(v)=a(w)$. The equivalence `chartArrows`
therefore gives a transition arrow between the direct pullbacks of the
universal unframed object along $a(v)$ and $a(w)$. Injectivity of the
chart labels turns the scalar identities and compatibility with restriction
into the cocycle laws in `quotientCocycle`.

For affine coefficients `exists_quotientLift` applies fppf stack descent
along $P\to T$. It gives a Picard object $Q$ over $T$ and an identification
on $P$ lifting the given chart point. On each overlap, composing the first
identification with the inverse of the second recovers the transition
arrow. Thus the frame difference of the two restrictions is exactly
$g(v,w)$. This calculation supplies the data for comparing $P$ with the
torsor of frames of $Q$.
