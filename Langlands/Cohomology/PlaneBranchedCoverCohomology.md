# Constant-coefficient cohomology of finite branched coverings of the plane

The predicate `IsFiniteBranchedCover Ψ` on a continuous map `Ψ : C(X, ℂ)`
requires a closed map, finite fibres, and `IsCoveringMapOn Ψ Bᶜ` for some finite
set `B` of possible branch values. For a Hausdorff `X` and a finite module `M`
over a commutative ring, `good_top` gives `Good I ⊤` for an injective resolution
`I` of the locally constant function sheaf. This means vanishing in degrees at
least two and finiteness in degrees zero and one. The proof uses the sheeted-open
calculation and Mayer–Vietoris lemmas in `PlaneCoveringCohomology`.

## A convex open with one possible branch value

Let `V` be a convex open containing `b` and suppose the map is a covering over
`V \ {b}`. A positive-degree class on the preimage of `V` vanishes near each point
of the fibre over `b` by `exists_res_eq_zero` from `OpenMayerVietoris`. Finiteness
and Hausdorff separation give disjoint open neighbourhoods of the fibre points
inside those vanishing neighbourhoods. The complement of the image of the
complement of their union is open because `Ψ` is closed. Intersecting it with
`V` gives an open neighbourhood `N` of `b` whose preimage lies in the union. The
finite disjoint gluing lemma gives vanishing on that preimage.

For `oneBranch_eq_zero`, take the open obtained from `V` by removing the upward
vertical ray from `b`. A point of `V` slightly below `b` is a star centre. Any
segment from that point to another point in the slit avoids the ray, by comparing
real parts and then imaginary parts. Cover `V` by the slit and a narrow open
vertical band within `V` that contains the part of the ray in `V` and extends
slightly below `b`. Their intersection is the same slit in the band and has a
star centre below `b`. Both slits avoid `b` and are sheeted. Restriction to the
band therefore detects vanishing in all positive degrees.

Cover the band by a rectangle around `b` contained in `N` and the part of the
band above a positive height relative to `b`. These two opens overlap. The upper
open and the intersection are convex opens avoiding `b`, so both are sheeted.
The class is zero on the rectangle by restriction from `N`. The Mayer–Vietoris
vanishing test for nested sheeted opens first gives zero on the band and then
gives zero on the preimage of `V`.

For `oneBranch_good`, the opens obtained from `V` by removing the upward and
respectively downward rays are both sheeted. They cover `V` besides `b`. A
locally constant function on the preimage of `V` is determined by its
restrictions to both preimages and its values on the finite fibre over `b`.
The two preimages have finitely many sections for finite coefficients, so
there are finitely many sections on the preimage of `V`.

## Gluing along half-planes

Choose a real linear projection `ℓ : ℂ →L[ℝ] ℝ` that is injective on `B`. Among
projections `Re + t Im`, coincidences for distinct points of `B` exclude only
finitely many values of `t`. Induct on the number of values in `B` below the
level defining a left half-plane. With zero values, the half-plane is sheeted.
Otherwise the largest projected value below the level is isolated in a strip
at the right of that half-plane. The half-plane is the union of this strip and
a smaller left half-plane, with a branch-free strip as intersection. Apply the
one-value result on the isolated strip and the inductive result on the smaller
half-plane, then `good_of_le_sup` on their preimages. For the whole plane, use
a left half-plane containing `B` and an overlapping right half-plane beyond
all its points. The right half-plane and the intersection are sheeted, so the
same Mayer–Vietoris gluing proves `good_top`.
