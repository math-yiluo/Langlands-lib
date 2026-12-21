# Norm boundaries and the two cohomological factors for elliptic SL₂

This is a consequence of the norm boundary isomorphism, the quadratic dual
point calculation and the matrix model of the splitting cocycle. The factors
use the conventions of Langlands and Shelstad, *On the definition of transfer
factors*, §§2.3, 3.2 and 3.4, for the quasi-split case.

For the norm-one torus of a finite extension $E/F$ in characteristic zero,
let $x,y$ be boundary classes of $t,u\in F^\times$. The isomorphism in
`normBoundary` identifies $x=y$ with $t/u$ being a norm. Thus
`Data.SL2EllipticTorus.classSign_boundary` gives the sign of membership in
the norm group. In the quadratic nonarchimedean local case,
`quadraticKappa_boundary_pairing_div` combines this observation with
`quadraticKappa_pairing_div` to evaluate the pairing on $x/y$.

Write $E=F(\omega)$ with $\omega^2=d$ and let $\kappa$ denote its norm sign.
Given `LocalClasses d` and a match of $z$ with $\delta$, `orbitalUnit` is
$\delta_{01}/\operatorname{im}(z)$, using indices starting at zero.
Regularity makes the denominator nonzero and the trace-fibre calculation in
`LocalClasses` gives the same for the numerator.
`splitting_classSign_boundary` uses the boundary of $4d(st)$ from
`SplittingBoundary`, multiplicativity of the sign and `normWeight_splitting`.
Taking the second boundary at `orbitalUnit`, `splitting_classSign` gives

$$\kappa(-1)\kappa(st)\,\mathrm{classSign}(z,\delta).$$

The variant `splitting_classSign_of_transporter` assumes `TransporterStatement`.
It uses `conjugacy` to find a rational general linear conjugator. Its determinant
has boundary the transporter class and norm sign the relative matrix sign.

Over a nonarchimedean local field,
`exists_deltaI_mul_deltaIIIOne_of_boundaries` takes witnesses for the
splitting and relative classes on the simply connected preimage torus. It
assumes the first maps to `splittingBoundaryClass` at $st$ and the second
maps to a boundary of `orbitalUnit`. The result constructs values of
$\Delta_I$ and $\Delta_{III_1}$ with the displayed product by applying
`quadratic_isDeltaI_mul_isDeltaIIIOne_iff`. Identifying those images for
particular group and pinning data is a separate geometric problem.
