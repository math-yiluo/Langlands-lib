# Bounds and leading terms between two shifted apartments

This is an internal two-apartment version of the shift calculation in
`FacetOriginEquivariantProof`. Let $H,J$ be the images of torus shifts
at positions $v,w$, and write $g$ for the change of chart. For a rational
group element $n$ denote its geometric image by $n_K$. The relevant
geometric point at the origin is
$$
q=Jg^{-1}n_KH^{-1}.
$$

## Lattice bounds

`OriginMove.bounds_of_zero` applies `Chart.splitBound_map_of_zero` to a
point and its inverse. Preserving the origin bound in both directions at
depth zero therefore suffices at every rational depth. By the shift
formula and the definition of recharting, the target bound for
$\operatorname{Ad}(n_K)X$ is the origin bound for
$\operatorname{Ad}(q)\operatorname{Ad}(H)X$. The source bound is the
origin bound for $\operatorname{Ad}(H)X$. Every vector has this form.
This gives both implications of `OriginMove.bounds_iff`.

## Leading terms

At tame depth $d$, `reduces_leading` computes the reduction of
$\pi^{-d}\operatorname{Ad}(H)X$ after scalar extension. A root with value
$s$ on $v$ contributes the factor $\pi^s$, so the normalization divides
its coefficient by $\pi^{d-s}$. The calculation uses `reduces_scaled` and `reduces_shifted`
from [the origin equivariance proof](FacetOriginEquivariantProof.md). For the changed
chart, `reduces_target` cancels the outer conjugation by $g$, leaving
$\pi^{-d}\operatorname{Ad}(J)\operatorname{Ad}(g^{-1})Y$ in the original
coordinates.

Suppose an integral section $s$ has generic point $q$. When $Y=nX$, the
second normalized vector is the image of the first by $\operatorname{Ad}(q)$.
The adjoint compatibility of the origin model gives `leading_of_section`.
It identifies the expanded target leading term with the adjoint action
of the reduction of $s$ on the expanded source leading term.

For `inverse_leading`, take the source vectors to be the inverse translates
of the given target vectors in the two fields. Equal target leading terms
give equal images under the same adjoint action, since the two sections
have equal reductions. Injectivity of this action and of expansion in the
common split chart gives equality of the inverse leading terms. The sections
are fixed throughout the calculation and work simultaneously at every
tame depth.
