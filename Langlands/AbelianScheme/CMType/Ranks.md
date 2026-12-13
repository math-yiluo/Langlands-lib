# Specializing CM characteristic polynomials

The module gives the arithmetic and linear algebra behind the rank condition in `CMTypeIntegralModelStatement`. It uses the valuation defining `Shimura.harrisPrime` and works without any unramifiedness assumption.

## Multiplicities under reduction

Let $R$ be a characteristic-zero DVR with a ring homomorphism $\rho$ to $\overline{\mathbb Q}_p$ whose image lies in its valuation ring $V$. Let $\theta$ be a ring homomorphism from $\mathbb C$ to $\overline{\mathbb Q}_p$, and let $\Phi$ be a CM type on $L$. For $x\in\mathcal O_L$, suppose $P\in R[T]$ satisfies
$$
 \rho(P)=\prod_{\sigma\in\Phi}(T-\theta(\sigma(x))).
$$
Then `residue_multiplicity` identifies the root multiplicity of one in the reduction of $P$ with the number of $\sigma\in\Phi$ such that $x-1$ belongs to `Shimura.harrisPrime p θ σ`.

The map `integralCharacter θ σ` is the composite $\theta\circ\sigma$ on $\mathcal O_L$ with values restricted to $V$, using `Shimura.valuation_embedding_le_one`. Its value at $x$ reduces to one exactly when the valuation of the image of $x-1$ is less than one, by the description of nonunits in $V$. The displayed identity holds over $V$ by injectivity of the inclusion of polynomial rings. Reduction of $\rho$ to the residue field of $V$ kills $p$, which is nonzero in $R$. Its kernel is therefore a nonzero prime of a DVR and hence is the maximal ideal. This embeds the residue field of $R$ into that of $V$. The lemma `Polynomial.eq_rootMultiplicity_map` preserves multiplicity along this embedding. After reduction over $V$, the roots form the multiset of reduced character values, including repetitions, so counting ones proves the formula.

## Rank of an idempotent

For an idempotent $f$ on a finite-dimensional vector space over a field, `rank_idempotent` applies `FiniteMatrixGroup.charpoly_eq_of_mul_self_eq_smul` with scalar one. The characteristic polynomial is
$$
 (T-1)^{\dim\operatorname{im} f} T^{\dim\ker f}.
$$
The second factor has no root at one. Thus the rank is the multiplicity at one even in positive characteristic and even when the rank exceeds the characteristic.
