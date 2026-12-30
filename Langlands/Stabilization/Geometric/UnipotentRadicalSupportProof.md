# Rational representatives in parabolic induction

`unipotentRadicalSupport` proves `UnipotentRadicalSupportStatement`. The
geometric argument applies to an arbitrary subset $c$ of the local points.
The application to orbital classes then gives elliptic support and the
measured constant-term matrix.

## From an open intersection to a rational point

Write $\Delta_V$ for the diagonal from rational points of $U$ to the product
of its coefficient points at the places in $V$. For a homomorphism $q$ into
the target component with index $k$, `GlobalKGroup.coefficientImage_diagonal`
proves
$$
G.\mathrm{coefficientImage}(V,k,q,\Delta_V y)
=G.\mathrm{rationalAt}(V,k,q(y)).
$$
At each place, `rationalCoeffEquiv_map` compares the rational images, and
`affinePointsTarget_naturality` commutes the map on coefficient points with
extension of scalars. Both sides then use the same base change equivalence
and localization isomorphism.

In `GlobalLeviEmbedding.HasOpenRadicalIntersection.exists_unipotent`, let
$l:M_i\to P$, $j:U\to P$ and $p:P\to G_{m(i)}$ witness the hypothesis,
so $p\circ l=m_i$. The rational Levi condition gives affineness of $P$
over $F$, and $j$ is a closed immersion, so $U$ is affine. The radical
condition gives smoothness, connectedness, unipotence and normality of its
image in $P$. By `unipotentWeakApproximation`, the nonempty interior of the
prescribed set of radical parameters contains $\Delta_V y$ for some
$y\in U(F)$. The theorem `unipotentRadicalProduct` makes
$$
g=m_i(x)\,p(j(y))
$$
unipotent. Multiplicativity of localization and the diagonal identity for
$q=p\circ j$ put the localization of $g$, with its specified component
index, in $c$. This only uses the interior in the parameter space.

## Elliptic support and the constant term

Fix a source lift $Q_y$ with orbital index $\mu_y$. For any unipotent
index $e$ with $I.\mathrm{res}\Gamma(e,\mu_y)\ne0$, the hypothesis supplies
an orbital class $c$ with label $e$ and the indicated open intersection.
The Jordan decomposition $x_y=s_y u_y$ identifies $s_y^{-1}x_y$ with the
unipotent factor $u_y$. Apply the preceding argument to this factor.

In `elliptic_of_rational_point`, the resulting rational point is unipotent
at every place by `GlobalKGroup.unipotentAt`. The set $V$ of the coefficient
case contains the infinite places, so `GlobalKGroup.boundedOutside_of_unipotent`
gives boundedness outside $V$. Thus `RationalOrbit.ofUnipotent` gives a
rational orbit with semisimple part one. Membership of the localized point
in $c$ identifies the orbit's class with $c$. Its label is unipotent, and
`unipotentClass` with the stated hyperspecial levels puts it in
$\Gamma_{\rm ell}$.

Now assume semisimple support and take the finite family $P$ indexing the
rational unipotent labels as in the statement. Write $e_x$ for the orbital
index of $P_x$ and $r_P(x),r_Q(y)$ for the measure ratios. The matrix clause
of `unipotentInductionRow` characterizes the constant-term identity by
vanishing at nonelliptic unipotent indices and the entrywise equations
$$
b_{yx}=r_Q(y)\,I.\mathrm{res}\Gamma(e_x,\mu_y)/r_P(x).
$$
A nonzero coordinate at a nonelliptic unipotent index would contradict the
support conclusion. Thus the vanishing condition holds for all rows, and
function extensionality identifies the equations with equality to the stated
matrix. Conversely, that matrix satisfies the equations by definition and
the same vanishing supplies the constant-term identity.
