# Closed regular orbits over complete fields

This supplies the orbit topology for the regular orbital integrals in
Arthur, *A stable trace formula III*, §3, pp. 39–41. The argument uses
the geometric orbit theorem for a point fixed by a maximal torus and
extends the rational openness argument of `ToralOrbitRational` to a
complete nontrivially normed field of characteristic zero.

For a homomorphism of finite type coordinate algebras into a domain,
`image_neighborhood` factors through its image and localizes the
domain at a nonzero element to get a smooth map. The smooth open
mapping theorem gives an open set of points relative to the kernel
equations. Every point in this open set satisfying those equations
lifts, and the set contains the image of the principal open.

Apply this to the orbit map of a connected reductive group acting
on an affine scheme of finite type. Density gives a rational group
element in that principal open. Translation back gives a neighborhood
of the original point where every point of its geometric orbit lies
in the same rational orbit. If the point is fixed by a maximal torus,
its geometric orbit is closed. For a point in the closure of the
rational orbit, apply the neighborhood result there and use a point
of the rational orbit in that neighborhood to identify the two orbits.

For strongly regular conjugacy classes the torus is the full
centralizer. Combining the complete field argument at infinite
places with the finite place result gives `regular_closed`.
The open mapping theorem for a closed orbit then identifies the
centralizer quotient homeomorphically with the orbit and gives a
closed embedding into the group. Tests supported only modulo a
central torus still require a bound on the central translates.
