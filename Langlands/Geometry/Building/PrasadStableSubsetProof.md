# Descending the connected fixer of a stable set

`prasadStableSubset` proves `PrasadStableSubsetStatement`. First use
`unramifiedParahoricModel` in the original apartment over $K$ to obtain
the full model and its relative identity component. Galois conjugation
preserves the character valuation kernel. For $x\in\Omega$ and $\sigma$
choose $y\in\Omega$ with $\sigma y=x$. Applying the semilinear building
action to the fixing equation at $y$ shows that the conjugated point fixes
$x$. This proves stability of the full integral subgroup, so
`unramifiedNeutralModelDescent` gives the two models over $\mathcal O_F$,
their recovery after base change and the neutral integral point formula.

Quasi-splitness over $K$ gives the torus centralizer needed for the
Moy–Prasad filtration. By `unramifiedZeroFixerSharpComparison` and
`zeroPoints_inf_fixer_eq_moyPrasad_of_sharpComparison`, the parahoric at
$x$ is the intersection of the zero subgroup with its fixer. The private
lemma `zeroFixer_eq_intersection` intersects these identities. Membership
in one point parahoric supplies the zero condition since $\Omega$ is
nonempty, and the full family supplies the pointwise fixing equations.
