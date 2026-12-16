# Recognizing a single wall on the inducing Cartan

Let $D$ be a `RankOneCayleyChart` for $Q$. Write $H$ for the real coroot,
$c$ for the coroot sign in the zero Levi, and $B$ for the attached compact
zero Levi Cartan. Let $E$ consist of the original Cartan roots $\gamma$
with $\exp(\pi i\gamma(H))=-1$.

`RankOneCayleyChart.IsReducing` requires all three conditions below for
an inducing representation $\delta$ and exponent $\eta$.

* $\eta(H)=0$.
* $\delta(c)$ acts on the whole space by $-(-1)^{\lfloor |E|/4\rfloor}$.
* For some Borel and Haar choices there is an embedded identity-component
  discrete series with parameter $p$ on $B$, in the sense of
  `HasConnectedDiscreteSeriesParameter`, and
  $\langle p,\gamma|_B\rangle\ne 0$ for every $\gamma\in E$.

## Equivalence with the wall prescription

For a connected ambient group and an irreducible inducing discrete series,
`exists_isReducing_iff` identifies the existence of such a chart with
$\eta=0$ and `HasOnePairWallSeries`. This is a derived characterization
of the prescription in `CayleyWallDecomposition`.

The coroot spans the split part by `splitPart_eq_corootSpan_of_compact`.
The scalar condition supplies an eigenvector since the representation is
nonzero. Now `hasOnePairWallSeries_of_regularOnNegativeCorootRoots` gives
the prescription.

Conversely, `exists_embedding_of_finiteIndexModel` recovers the inducing
action inside a unitary representation given in a finite-index model. The
identity-coordinate inclusion is twisted by the chosen representative of
the trivial coset. Acting first by the inverse representative cancels this
twist, so the squared norm is the squared norm of the original vector.
Unitarity and equivariance remove that extra action. Transporting back
through the model isometry gives the embedding.

`isReducing_of_wallLeviSeries` restricts this embedding to the identity
component and recovers the parameter $p$ by `wallLeviForm`. The prescribed
Harish-Chandra parameter vanishes on the compact normal since it is imaginary
and its pairing with the inverse root vanishes. Hence `wallParameterLift`
recovers it from $p$. Apply `isSingularOnlyAt_wallParameterLift_iff` for
regularity on $E$. The coroot sign acts on the whole induced model by the
prescribed scalar by `wallLeviSign_action_of_induced`, and
`coroot_parity_of_single_pair` computes this scalar from $E$.

## Implication for induction

For connected full real points, `reducible_and_hasCayleyDecomposition_of_isReducing`
proves both reducibility and the transformed decomposition. The wall theorem
gives two orthogonal irreducible unitary fine limits. The first summand is
a nonzero closed invariant subspace and is proper by orthogonality to the
second. `hasCayleyDecomposition_of_fineLimits` realizes the two limits as
transformed inductions. The result makes no assertion that every reducible
induction satisfies the test.
