# Partial normalization of the compact-point adjacent-swap integral

Let \(F\) be a number field with compact additive adele quotient. Fix a
block shape, adjacent indices \(j,j+1\), and a standard compact point
\(k\). `adjacentSwapCompactIntegral` is the adelic intertwining integral
at \(k\) for the adjacent-swap Weyl point and the source and target
unipotent maps. Its parameter is a vector of exponents for the block
determinants.

For a block section \(\phi\),
`exists_differentiableOn_adjacentSwapBlockSectionRestrictedIntegral`
gives a right half-plane of holomorphy in \(z\) for the two-block
integral at the identity of the twisted restriction. The integration
domain consists of matrices integral at the finite places outside \(S\).
The normalized restriction is a cuspidal-pair section, and the
restriction of the full rectangle measure to that domain is dominated
by the full measure. The ordinary block-swap holomorphy theorem applies
to this restricted measure.

## Meromorphic comparison

`partialNormalizedAdjacentSwapValue_extends_restrictedIntegral` assumes
the adjacent-swap unipotent data, a block section spherical outside
\(S\), and the three spectral presentations of
`intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul_in_halfPlane`.
It also assumes a partial pair \(L\)-function \(L\) for the first block
and the contragredient of the second, and a meromorphic function \(M\)
agreeing on a right half-plane with the adjacent-swap integral on a
parameter slice \(s(z)\) satisfying \(s_j(z)-s_{j+1}(z)=z\).

The function \(M(z)/(L(z)/L(z+1))\) is meromorphic on \(\mathbb C\).
There is a right half-plane on which the restricted integral is
holomorphic and agrees with this quotient. The proof takes the
intersection of the convergence and agreement half-planes, where the
adjacent-swap Euler product factors \(M\) into the partial scalar and
the restricted integral. The nonvanishing bound for the scalar permits
cancellation on a possibly smaller right half-plane.

## Origin

The local pair ratio and its product over places are described in
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22
(1989), §I.1, p. 607 and §II.1, pp. 643–644
(`moeglin-waldspurger-1989-residual-spectrum`). The comparison here
removes the partial Euler-product ratio from an adjacent-swap evaluation
by combining the half-plane factorization with holomorphy for the
restricted rectangle measure.
