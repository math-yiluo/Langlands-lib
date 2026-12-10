# Alignment of the two outer residue segments

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.6.2, printed p. 620,
identify the two segments that contribute to the residue after the shorter Speh
block is moved past the discrete block. Write `k = a + 1` and `c = s₀ + k/2`.
After removing the common twist by `c`, the two outer segments are `Δ[-k]` and
`Δ'[s₁ − c]`.

The proof applies the isomorphism in `IsSpehDiscretePairPoint` to identify the
center cuspidal data after the imaginary twist. The real part of `s₁ − c` is then
the absolute difference of the center offsets. Moving from the centers back to
the beginnings gives the right beginning `Δ.base[max(ℓ − ℓ', 0)]`, with `ℓ` and `ℓ'`
the two segment lengths.

On the integral twist line through `Δ.base`, the two intervals are
`[-k, ℓ − k − 1]` and `[max(ℓ − ℓ', 0), max(ℓ, ℓ') − 1]`. The bound
`k ≤ min(ℓ, ℓ')` gives precedence. The intervals for the exact union and
intersection segments are identified by their endpoints. The proof uses
`Segment.HasIntegralCoordinates` to deduce the support identities and omits the
intersection when `k = min(ℓ, ℓ')`.
