# A Weil cycle for an auxiliary character

This is a calculation in the Weil chain model of the integral test in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.6.5, pp. 846–847. Use the dual coordinates of `DualCoordinates`
for \(B\to C\) and the maps \(h,d\) of the auxiliary group \(Z\) in
`SharpInertia`. Write \(f\) for the homomorphism from inertia to the
global Weil group.

Fix \(i\) in inertia. An `InertiaCharacter` specifies a character
\(\chi: Z\to\mathbb C^\times\) and cocharacters \(x\) of \(C\) and
\(y\) of \(B\) such that
\[
 \langle t,x\rangle=\chi(h(t)),\qquad
 \langle d(z),y\rangle=\chi(z)/\chi(i(z)).
\]
The second equation records an inverse displacement. In particular,
the character on the auxiliary group may move under inertia.

`InertiaCharacter.cycle` is the sum of the bar \([f(i)]\otimes x\)
and the vertex \(y\). Its differential is zero because every dual
point evaluates to one on that differential. Indeed evaluation against
a boundary gives two inverse factors by the displayed identities and
equivariance of \(h\). The proof that dual points separate uses the
circle characters of the cocharacter group.

For a lifted parameter take \(z\) above its second entry. Evaluating
the cycle gives the first entry evaluated on \(x\), multiplied by
\(\chi(z)/\chi(i(z))\). `Edges.evaluate_inertia` identifies the product
with \(\chi\) of the central inertia value when inertia fixes the
auxiliary centre. Only the restriction of \(\chi\) to that centre matters.

`Edges.integral_iff_of_transfer` applies this identity to `IntegralEdge`.
It assumes an integral presentation by unit tensors, separating central
coordinates, and a transfer giving the global pairing on cycles. If the
elementary norms in the integral presentation are images under transfer
of the cycles just constructed with the specified central coordinates,
the covering condition is equivalent to triviality on the integral
factor. The hypothesis on images is independent of the parameter.
