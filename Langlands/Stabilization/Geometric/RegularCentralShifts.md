# Coherent central translations of regular lifts

The products of Levi evaluations in Arthur, *A stable trace formula III*,
§3, pp. 39–41, involve choices of ordinary lifts modulo a central torus.
The following construction separates the local translation of each
measured point from a translation common to a stable family of lifts.
It allows several components.

Write \(R_t(x,y)\) if \(x\) is geometrically conjugate to \(t y\)
under the specified frames. Compatibility of the central torus with
the frames allows simultaneous translation of the two points.
Consequently relations compose by multiplication of the central
points and reverse by inversion. The fibre of \(x\) is the set of
\(y\) related to \(x\) for some \(t\). Related points give equal
fibres. Choose one `reference` point from each nonempty fibre, and
let `offset` be a shift relating \(x\) to that reference point.

If \(R_u(x,x)\) implies \(u=1\), two shifts relating \(x\) to the
same point coincide. Thus \(R_t(x,y)\) implies
\[
 \operatorname{offset}(x)=t\,\operatorname{offset}(y).
\]
The proof uses the common reference point and composition of the
relations. Only the stabilizer condition at \(x\) is needed.

For a global lift regular modulo the central torus, `free_at` verifies
this condition at each place. A frame compares a component to itself
by the identity. Over the algebraic closure the translated point is
therefore conjugate to the original point. The geometric stabilizer
condition makes the central translation trivial there, and faithful
flatness gives the equality over the local field.

The tuple `offsets` is consequently constant on geometrically
conjugate regular lifts. After ordinary conjugation and central
translation by \(z\), it is multiplied by \(z\) whenever the resulting
point is regular modulo the torus. These identities hold for any
fixed choice of the reference points.
