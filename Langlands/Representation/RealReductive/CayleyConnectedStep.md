# Doubling a sum of limits on a connected group

`P.HasLimitSumThrough σ ν t lam n` combines two facts about the
normalized induction of $\sigma$ from $P$ at exponent $\nu$.

* The induction is unitary and is an orthogonal sum of $2^n$ irreducible
  unitary limits of discrete series on the compact Cartan $t$. They share
  a parameter $\lambda$ regular on compact roots. The positive systems
  may differ, as in `HasLimitSumAt`.
* Some compact Cartan subalgebra of the inducing zero Levi contains the
  trace-dual vector of $\lambda$, viewed in the ambient algebra.

The second fact lets one control stabilizers at the next wall. The
rank-one results below assume the ambient real reductive group is
connected. They use `hasWallDoubling` from `CayleyConnectedWall`, so
connectedness of the whole intervening zero Levi is unnecessary.

## The terminal wall

For a rank-one chart of $Q$, `terminal_sumThrough` starts with an
irreducible discrete series of its zero Levi and a connected discrete
series parameter $p$ on the Cartan cut out by the chart. Assume that
the centralizer of the dual vector in the ambient compact Lie algebra
is abelian and that the coroot sign acts on a nonzero vector by the
coroot parity sign. The conclusion is `HasLimitSumThrough` at exponent
zero, with $n=1$ and parameter the lift of $p$ by zero on the normal.

As in `CayleyVectorDescent`, abelianness gives compact regularity.
Any additional singular root would be orthogonal to the wall root,
contradicting regularity on the inducing Cartan. The central involution
acts by the prescribed scalar on the entire coefficient. For this single
singular pair the scalar equals the residual sign. The argument of
`CayleyChainTerminal` now gives integrality, the two adjacent chambers
and the finite-index model from the connected discrete series embedding.
Zero translation gives a wall limit. Apply the first wall identity and
use `wallLeviForm_vector` for the Cartan through the dual vector.

## The extension step

For a finer pair $P$, `sumThrough_of_normal_zero` takes an irreducible
discrete series $\sigma$ of its zero Levi and an imaginary exponent
vanishing on the split part of $Q$. The regular element of $Q$ must lie
in the closed chamber of $P$. Assume the coroot sign belongs to the
inducing zero Levi and has a nonzero eigenvector in $\sigma$ with the
parity eigenvalue. Fix an inverse Cayley parameter regular on compact
roots and zero on the normal. For an irreducible component constituent
of the transported coefficient, suppose `HasLimitSumThrough` holds
on the identity component of the zero Levi of $Q$ with the inner
exponent and the restricted parameter. The conclusion for $P$ has
exponent $n+1$ in the summand count.

The two hypotheses bundled in the inner sum enter separately.

* As in `CayleyChainIntegrality`, perturb the parameter to get adjacent
  chambers. The parity eigenvector fixes the scalar of the central sign
  in the inner induction. Embed the component induction into that model
  and use its Cartan central action from the sum of limits to obtain
  integrality. This gives a compact-regular wall.
* Transport the inner compact Cartan through the parameter vector.
  As in `CayleyChainVector`, its Cartan subgroup consists of compact
  elements commuting with the vector, hence lies in the signed extension.
  The Cartan bound gives the stabilizer bound. Together with the parity
  eigenvector this yields `componentExtension_of_innerWallTest`.

The discrete series hypothesis supplies unitarity. Apply the second wall
identity to double the count and transport the Cartan through the vector
back to the original zero Levi.

`extend_sumThrough` applies this step at zero exponent when the inner
parameter has dual vector $x$ in the chart's zero Levi Cartan and the
centralizer of $x$ in the ambient compact Lie algebra is abelian. It
retains the discrete series, closed chamber, parity and component
constituent hypotheses. Both inner compact Cartans contain $x$ and thus
coincide by `HasAbelianCompactCentralizer.cartan_eq`. Transport the
inner form to the chart and lift by zero on the normal. This preserves
$x$ and gives compact regularity, as required for the step.
