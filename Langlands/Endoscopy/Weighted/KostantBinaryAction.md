# The two inverse root actions on a toral vector

Let a split pinning over a field $k$ have Kostant root maps with all
coefficients equal to one. At a simple root $\alpha$ write $e$ for the pinned
vector and $f$ for the tangent at zero of the negative map. This tangent
is `KostantRootMaps.oppositeVector`. Equivariance gives it weight
$-\alpha$ by `LinkedRoots.tangent_mem`.
`KostantRootMaps.binary_double` gives $[[e,f],e]=e+e$ by the negative
bracket formula in `RationalPinnedProof` followed by the coroot action
`PinnedOrbit.coroot_bracket`. This identity is valid even in characteristic
two.

Suppose $k$ is infinite, so that `KostantRootMaps.binary` gives a
homomorphism $P$ on $\mathrm{SL}_2(k)$. For $H$ a toral vector whose
coordinate point is $x$, put $d=x(\alpha)$. Then `binary_upper_action`
and `binary_lower_action` give

$$
 \operatorname{Ad}(P(u(t))^{-1})H=H+td e,\qquad
 \operatorname{Ad}(P(l(t))^{-1})H=H+t(-d)f.
$$

Here $u$ and $l$ are the upper and lower additive one-parameter subgroups.
For both formulas `fieldRootPoint_coeff` uses naturality of `rootPoint`
along the canonical isomorphism from the self-coefficient test scheme to
the base point. Inversion negates the parameter by additivity.
`root_displacement` then applies `Cameral.Wall.adjoint_point` with that
negated parameter and removes the identity scalar extension. The upper
map has tangent $e$ by the coefficient normalization. In the lower case
linearity of the toral coordinate evaluates the opposite weight at $-d$.
