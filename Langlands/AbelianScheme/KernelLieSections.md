# Lie sections of finite group schemes and of closed subgroups

Let $S=\operatorname{Spec} k$ for a field $k$, and write $R=\Gamma(S,\mathcal O_S)$.
The two results in `Langlands.AbelianScheme.FrobeniusLieRank` relate the
sheaf definition of Lie to calculations with finite subgroup schemes.
They apply in particular to subgroup schemes of a Frobenius kernel, where
smoothness need not hold.

## Closed immersions

`lieMap_injective` says that a closed immersion of group schemes $G\to H$
over $S$ induces an injection on global sections of Lie. The proof first
works with a closed immersion of schemes over $S$ and compatible rational
points. The induced map on local rings is surjective. Thus a derivation on
the source stalk is determined by its values on the images of germs of
functions on the target. By `tangentSpaceAtPointDerivationEquiv_dualMap`
these values are exactly the ones computed by the image tangent vector.
Injectivity follows from the equivalence between tangent vectors and stalk
derivations. At the two identity sections the tangent map is the Lie map
by definition.

## Finite groups

Suppose $G\to S$ is finite. Let $B$ be the coordinate algebra of $G$,
with augmentation $\varepsilon:B\to R$ given by the identity section, and
put $I=\ker\varepsilon$. Then `cotangent_finrank_eq_lie` gives

$$
\dim_R I/I^2 = \dim_R \Gamma(S,\operatorname{Lie}G).
$$

The proof uses the affine comparison for differentials. On each affine
open in the source over an affine base, `relativeDifferentialsAffineChartSquareMap`
and `relativeDifferentialsSpecMap` identify the restriction to the spectrum
of the section ring with the sheaf associated to the Kähler differentials.
This proves quasi-coherence using `IsAffineLocallyQuasicoherent.isQuasicoherent`.
It supplies the hypothesis of `IdentityCotangent.pullbackSectionsEquiv`
without any smoothness assumption. As in `IdentityCotangent.sectionsEquiv`,
the latter equivalence, the affine comparison on sections and the
augmentation cotangent equivalence identify the global sections of
$e^*\Omega_{G/S}$ with $R\otimes_B\Omega_{B/R}\cong I/I^2$.
Here $e$ is the identity section.

The base has one point, so each linear functional on the global sections
of a module sheaf extends uniquely to a sheaf functional. Its component on
the empty open is forced to be zero. Thus global sections of the sheaf
dual give the ordinary linear dual. The space $I/I^2$ is finite dimensional
by `Algebra.SectionJet.finite_cotangent_of_finiteType`, since $B$ is finite
over $R$. Taking its linear dual preserves dimension, giving the equality.
