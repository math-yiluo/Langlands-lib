# Fixed kernels for geometric Frobenius

For a commutative group scheme $J$ with integral model $M$ over a valued
field $F$, `PeriodicDescent M K σ` combines two conditions on a valued
extension $K/F$ and an $F$-automorphism $\sigma$ of $K$. The fixed field is
$F$, and for every $n>0$ and every integral point $a$ of the base changed
model there is an integral point $d$ with $a\sigma^n(d)=d$. Here $\sigma$
acts on points by conjugating their coefficients.

Suppose $F$ is a nonarchimedean local field and $M$ is smooth with
geometrically connected fibres. Let $K$ be the completion of the maximal
unramified extension and let $\sigma$ act through a lift of geometric
Frobenius on the separable closure. `completed_periodicDescent` obtains the
fixed field from `completedFixed` using the lift criterion in
`completedPoints`. Geometric connectedness passes to the special fibre,
giving the connectedness required by `completedLang`. This supplies the
Lang solutions in all positive degrees.

Given a bounded torus model $D$ of $J$, take the projection from local
Picard points for $M$ to those for the neutral model of $D$.
`PeriodicDescent.neutral_finite` applies `periodicKernel_finite` with the
integral kernel test `neutralProjection_eq_one` to any such action
preserving and reflecting integrality. Affineness and local finite type
follow from the multiplicative type of the torus. For the completed field,
`completedFieldAut_integer` gives integrality preservation and reflection.
Thus `completed_neutral_finite` proves finiteness of the kernel fixed by
each positive Frobenius power.

This supplies the finite kernel factors needed when using Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Corollaries 8.1.14 and
8.2.10 for a family of degrees. Finiteness of the twisted action groupoids
is a separate issue.
