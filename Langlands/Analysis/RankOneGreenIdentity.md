# Subspaces controlled by a rank-one Green identity

For vectors $v_i$ and boundary values $b_i$ in complex inner product spaces,
`HasRankOneGreenIdentity` is the equality

$$(\overline{t_i}^2-t_j^2)\langle v_i,v_j\rangle
=(\overline{t_i}-t_j)\langle b_i,b_j\rangle.$$

It is motivated by subtracting radial equations with parameters $\mu-t_i^2$
at a common real threshold $\mu$. The result here assumes the identity. In
particular, it imposes no equality on a Gram entry when $\overline{t_i}=t_j$.

Write $V,B$ for synthesis with the vectors and boundary values. Suppose that
the index set $I$ is finite, the boundary values are nonzero, and the rates
are distinct, with positive real part and modulus at most $R>0$.
`HasRankOneGreenIdentity.exists_subspace` gives, for each real $\mu$, a
finite-dimensional space $Y$ satisfying

$$|I|\le 8(\operatorname{rank}B+\dim Y).$$

Every $y\in Y$ equals $Vx$ for some $x$ with $Bx=0$ and

$$\operatorname{Re}\langle y,V((\mu-t^2)x)\rangle
\le (\mu+(1+R)^4)\|y\|^2.$$

To see this, partition the indices into four sets. Positive and negative
imaginary parts give two sets. Within either set one can cancel
$\overline{t_i}-t_j$ in every entry and apply `BoundaryGramGrowth`.
For real rates take the half-line exponential vectors from `ThresholdExpansion`
with rates $\operatorname{Re}t_i$ and initial values $b_i$. Their Gram
entries agree off the diagonal with those of the original vectors, by
cancellation for distinct rates. Partition the real indices into two sets
according to which vector has larger norm, assigning ties to the set where
the original norm is at least the model norm. `BoundaryGramComparison` applies
within each set. A largest set has at least a quarter of the indices. In each
case the subspace estimate loses another factor of two and the boundary rank.
Extending coefficients by zero realizes both synthesis and the shifted
pairing on the original index set, where the boundary rank can only increase.
