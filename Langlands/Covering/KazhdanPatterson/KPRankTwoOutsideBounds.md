# Uniform trace bounds for the outside parameters of a discrete summand

`KPTraceCoverData.HasCofiniteBoundedOutsideParameters` concerns the rank-two cover of degree $n$ and twist zero, with a finite invariant measure on its automorphic quotient. For each discrete genuine automorphic summand $Y$, at all but finitely many finite places $v$ there is a pair $z$ satisfying `KPOutsidePrincipalEmbedding` for $Y$ and the three conditions

$$
|d|=1,\qquad d\overline{t}=t,\qquad |t|\leq \texttt{rankTwoTraceBound}(K_v,n),
\qquad t=z_0+z_1,\quad d=z_0 z_1.
$$

The first two conditions give `RankTwoMoments.Hermitian`. The exceptional set may depend on $Y$. The bound at a given place depends only on the completion and the covering degree.

This is the bounded version of `HasCofiniteOutsideParameters` needed to use the parameter functions of `KPRankTwoSatakeMoments` on the discrete spectrum. The proof of `boundedOutsideParameters_of_spherical` starts from a smooth irreducible spherical local model at a tame place. `kpTraceIsotypic` gives genuineness and unitarizability from the occurrence of the model in $Y$. The embedding of `exists_rankTwo_spherical_embedding` provides a principal series and the power formula for its parameters. The tame degree is a unit with normalized absolute value one, and the finite-place Hilbert pairing uses the inverse convention. Thus `rankTwoSphericalPair_bounds` applies to the very pair in the power formula.

For `eventually_boundedOutsideParameters`, `kpDiscreteSphericalComponent` gives cofinitely many tame places with sphericality at the adelic level. `exists_normalized_twisted_level` identifies the transported level with a normalized integral lift. Apply `kpDiscreteFiniteComponent` at that lift and use the spherical result on its local model.
