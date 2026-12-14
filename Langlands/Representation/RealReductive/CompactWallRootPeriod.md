# The compact root period and the remaining denominator

For a compact Cartan, a root $\beta$, and a finite set $S$ of forms excluding $\beta$, `compactWallResidualDenominator` is

\[
 D(x)=e^{\rho(S\cup\{\beta\})(x)}
       \prod_{\gamma\in S}(1-e^{-\gamma(x)}).
\]

The definition removes only the factor $1-e^{-\beta(x)}$ from the symmetric denominator expressed in exponential coordinates. If $e^{\beta(x)}=1$, the directional derivative of that factor along the compact coroot generator is $2i$, since the root takes the value $2i$ on its generator. The derivative of the full denominator is therefore $2iD(x)$. Cancelling the scalar proves `compactDirectionalPhase_eq_residual`, which gives $|D(x)|/D(x)$ with division by zero interpreted as zero.

## Why the period holds on the Weyl sum

At a rank-one wall point $b$ with compact logarithm $x$, `RealCartanRootTriple.exp_inverseCayleyRoot_eq_one` proves the period for the inverse Cayley root. Write $H$ for the split coroot and $E,F$ for its opposite real root vectors. The complex vector $H+i(E+F)$ is nonzero and the bracket with $x$ acts on it by the inverse Cayley root. Exponentiating gives the action of $b$. Since $b$ fixes all three real vectors, the eigenvalue is one.

For a compact inverse Cayley Cartan, a root with compact coroot generator equal to the Cayley normal is the inverse Cayley root. Both forms take value $2i$ on the normal. On the common tangent space the trace pairing with the normal is zero, so the trace-dual formula for the coroot and imaginary-valuedness make the root vanish there. These subspaces span the compact Cartan.

Coroot generators commute with Weyl transport by invariance of the trace pairing. Thus when the inverse Weyl action takes the normal to either sign of the generator of $\beta$, the transported root is the corresponding sign of the inverse Cayley root. `exp_root_weylInverse_eq_one` concludes that the exponential of $\beta$ at the inverse Weyl translate of $x$ is one, also after adding any tangential displacement before transport.
