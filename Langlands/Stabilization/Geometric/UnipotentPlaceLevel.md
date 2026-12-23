# Constructing a level from semisimple support

The ordinary domain of (2.8) in J. Arthur, *A stable trace formula I.
General expansions*, §2, includes indices detected by adjoint restriction
to proper Levis. `OrbitalLevis.Level.IdentityParts.finite_domain` gives
a finite enumeration argument on the identity part $p$. Its finiteness
assumption concerns $\Gamma_{\rm ell}\cap\Gamma_{\rm unip}$ of the full
group and of each proper Levi.

An elliptic index over $p$ is already unipotent. Otherwise a contributing
index is detected by some elliptic $\mu$ in a proper Levi. The corresponding
coordinate of the induction of $\mu$ at $p$ is nonzero. Hence the induced
vector at $p$ is nonzero, so `IdentityParts.induction` makes $\mu$
unipotent too. Taking the union of the finite supports of these vectors
in the invariant basis proves the claim. This argument allows nonorbital
basis vectors in the induced supports.

`CoefficientCase.PlaceLevel` keeps the underlying Levi system, the
ordinary and stable unit integrals, and the hypotheses on a single
enlargement. Its `level` uses `UnipotentInductionStatement` on the
semisimple support of induction to choose the enlarged identity parts.
The same statement gives the reverse support implication used in stable
restriction. `inputs` applies the product laws at those parts and the
finite enumeration argument above. It requires `TestData` for the
ordinary expansion on tests. Neither the ordinary expansion nor the
finiteness of the elliptic unipotent classes is deduced here.
