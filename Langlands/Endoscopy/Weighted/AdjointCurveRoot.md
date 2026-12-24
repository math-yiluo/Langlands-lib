# Root curves of prescribed height and parameter degree

Let $p$ be a split pinning, $\alpha$ a root of height $h\ge n+1$,
and $w$ a vector of weight $\alpha$. By `splitRootSubgroup`, there is a
torus-equivariant additive root map $x$ whose differential has image the
whole weight space. The tangent mapping to $w$ is represented by
$\epsilon c$ for some $c$ in the field. The curve in `root_curve` is
$g(t)=x(ct^{n+1})$. Naturality of the vector group point gives a single
representative over the polynomial ring, and $g(0)=1$.

## The adjoint polynomial

Use `Lie.finiteCoordinates` and restrict the adjoint representation to $x$.
Let $D_i$ be its divided powers, multiplied by $c^i$ and carried back to
the Lie algebra. The universal polynomial orbit of a vector has the
unscaled divided powers applied to that vector as coefficients by
`MatrixRepresentation.AdditiveFixedVectors.polynomialOrbit_coeff`.
An eventual vanishing bound on the operators therefore supplies one
expansion valid for all vectors and all test algebras.

As in `KostantRootAction`, evaluation over the dual numbers isolates the
first coefficient. The conjugation formula `Lie.equiv_adjoint_constant`
and `Lie.adjointDifferentialLieHom_apply_bracket` identify it with
$D_1=\operatorname{ad}(w)$. Evaluation over the field shows that
$B(T)=\sum_i D_i T^{(n+1)i}$ acts as $\operatorname{Ad}(g(t))$ at $T=t$.
The divided-power law gives $D_1D_i=(i+1)D_{i+1}$, so `derivative_stretch`
gives $B'=(n+1)T^n\operatorname{ad}(w)B$.

## Height bound

The finite-coordinate weight comparison and the dual-number parameter
calculation use the same arguments as `KostantRootAction`. Torus
equivariance implies that $D_i$ maps a weight $\beta$ to
$\beta+i\alpha$. With `Ngo.principalGrade_eq_weightSpace_positiveGm`,
compare pairings with the positive cocharacter to see that $D_i$ sends
grade $r$ to grade $r+ih$. Thus $D_i$ raises filtration by at least
$(n+1)i$, the exponent of its term in $B$. Summing proves `Raises p B`.
The calculation uses the full divided powers, so no division by a factorial
is needed for a root curve.
