# Galois comparison for an isomorphism of residue fields

Let $f:Y\to X$ carry $y$ to $x$, and suppose $\kappa(x)\to\kappa(y)$ is an
isomorphism. For a condensed $\overline{\mathbf Q}_\ell$-module $N$ on the
pro-étale site of $X$, `residueFiberTransport` compares its geometric fibre at
$x$ with the fibre of $f^*N$ at $y$. When both underlying spaces are
Noetherian, `residueTransport` gives an equivalence of representations of
$G_{\kappa(x)}$, using `residueGaloisEquiv` to restrict the second action.
In particular `residueRepresentation_semisimple_pull_iff` identifies the two
semisimplicity conditions.

The field isomorphism extends to an isomorphism $E$ of the chosen algebraic
closures. Its spectrum lies over $f$, and conjugation $\sigma\mapsto
E\sigma E^{-1}$ gives the change of group. Taking spectra reverses the
order in the conjugation identity. The resulting square in
`residuePointIso_square` is precisely the one required by `fieldTransport_pull`.
The pullback composition isomorphism then identifies evaluation at the
composite point with evaluation on $f^*N$. The two equivariance identities
compose, and `residueRepresentation_apply` identifies the operators with
the Galois actions. The change of group is surjective, so restriction has
the same image and hence the same invariant subspaces.

This is a derived step for passing between an ambient scheme and a stratum
in the generic stalk argument of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §7.7, proof of Proposition 7.7.4, pp. 129–131. It requires no
smoothness hypothesis on $f$ and makes no canonicity claim for $E$.
