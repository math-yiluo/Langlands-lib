# Passage through walls where the invariant integral extends smoothly

This gives the smooth case of the chamber comparison used for
Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123. It uses
part (c) of `invariantIntegralRegularity` on an ordinary connected real
group.

A `Cayley.Source` fixes a theta-stable Cartan, positive roots, a point $x$
of the rho cover, Iwasawa coordinates, Haar measures and a compatible
quotient measure. `Source.Avoids` requires $\beta(X)\ne0$ for each positive
noncompact imaginary root with $\xi_\beta(x)=1$. The local exponential
root equation implies $x\exp(tX)$ belongs to the noncompact regular set
for all small $t>0$. This permits compact imaginary walls along the ray
and noncompact imaginary walls at the initial point.

Suppose a surjective real linear map $M$ takes $X$ to $v$, and $v$ lies
in the closures of two sectors. Suppose also that the same Schwartz
function has invariant integral given on the two sectors by the same
nonzero scalar times functions $f,g$ of the $M$ coordinates, smooth at
zero, in the sense of `SectorValue`. Then `Source.equal` proves for each
$n$ that
$$
 D^n f(tv)=D^n g(tv)
$$
for all sufficiently small positive $t$, with the neighborhood allowed to
depend on $n$.

The proof uses the smooth extension on the noncompact regular set. For
each sector, the affine map $z\mapsto tv+Mz$ is open by surjectivity,
so zero belongs to the closure of its inverse image of the sector.
The sector is open, since away from the walls all signs are locally
constant. Regular points of the lifted exponential chart form an open
dense set. Intersecting with these points and a small neighborhood of
zero preserves the closure assertion (`patch_of_dense`). Thus the sector
identity gives a `Patch` for the extension at $x\exp(tX)$ by the cover
addition law (`Source.patch`). The derivative formula for both patches,
applied to lifts under $M$ of an arbitrary tuple of directions and
canceling the scalar, gives the stated equality.
