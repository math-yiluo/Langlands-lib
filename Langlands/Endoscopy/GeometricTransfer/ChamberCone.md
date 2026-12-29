# Smooth extension from an open chamber

The proof of (3) in Mœglin–Waldspurger, vol. 1, I.5.2, pp. 122–123
uses smooth extensions on individual chambers at the semisimple base
point. `Walls.extend_sector` gives an analytic criterion at the origin
for a finite arrangement of linear walls. The target may be any real
Banach space and the domain is finite-dimensional.

Let $U$ be an open neighborhood of zero. Assume $f$ is smooth on the
intersection of $U$ with an open sector and each Fréchet derivative,
including order zero, is bounded there. Then there is a smooth function
on the whole ambient space, bounded with all derivatives, which agrees
with $f$ near zero within that sector. For an empty sector the zero
function suffices. Different sectors may have different extensions.

First cut off $f$ by a smooth bump that equals one near zero and vanishes
outside a closed ball contained in $U$. On the ball the Leibniz estimate
bounds derivatives on the sector by finite sums of products of the given
bounds and compact bounds for the bump. Outside the closed ball the
product vanishes locally. This gives uniform bounds on the entire sector.

`Walls.oriented` reverses the sign of each form on the negative side of
the chosen sign pattern. `sector_iff` therefore describes the sector by
strict positive inequalities. For any nonempty cone of this form,
`ChamberExtension.extend_cone` removes one inequality at a time. If the
chosen form is $L_i$, normalize any common strict solution $v$ to
$v/L_i(v)$. Translation by a nonnegative multiple of this vector preserves
all the other strict inequalities. This allows `Slice.boundedSmooth`
to remove $L_i$ while retaining uniform bounds at every order. Induction
ends with the empty family of inequalities, whose cone is the entire
space.
