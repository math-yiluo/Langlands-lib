# The change of auxiliary character

The auxiliary kernel is an induced torus. The [torus correspondence](../TransferFactor/ToralRelativeStatements.md) therefore applies to the kernel, and restriction of a reductive character uses the pullback law obtained by descent.

`lambdaCharacter` proves [LambdaStatement](Lambda.md). The proof combines the [change of projected parameter](ZTwistProof.md) with the [normalized character laws](OmegaProof.md).

## Torus identification

For a torus cocycle, `corresponds_torus` uses `via_iff` to obtain the torus character and `pairs_of_via` to place it in the reductive pairing. Applying the involutive normalization and using uniqueness gives the equivalence with the normalized torus character. `zParameter` supplies the cocycle condition for the auxiliary parameter of any embedding in the fixed realization. Inversion of the auxiliary character is immediate from the two definitions.

## Variation

The theorem `zTwist` gives the unique twist $\nu$ and the parameter equality $b_g=i^*\nu\cdot b_f$. For the unique normalized character $\varphi$ of $\nu$, `corresponds_pull` pairs $i^*\nu$ with $\varphi\circ i(F)$. Now `corresponds_mul` and the torus identification give the asserted transformation of the auxiliary character.

If $\nu$ is a coboundary, its character is trivial by `corresponds_boundary`. If $\nu$ is pulled back from the quotient, its restriction is trivial pointwise by the equality of image and kernel in `zCentreExact`. In the latter case even the two projected parameters coincide.
