# Signed roots on a common torus of a covering Levi

The declarations in `CoveringLevi` use [the root comparison for a covering Levi](../DiagramLeviRoots.md).

For the root contribution to Waldspurger §2.7 and §5.4, this module compares two torus matches in the same root chart, with the type 3 correction of Errata §2 included. `CommonRoots` uses common characters, group denominators and signed denominators. The Lie denominators are obtained by dividing the signed denominators by the orbit multipliers at the respective semisimple shifts. `target` and `source` use this convention in `PinnedLieTarget` and `MatchedRoots`. Stability of the restricted roots follows from the diagram Galois action.

`argument` evaluates the centralizer root at the matched barred parameter via the norm differential. The orbit multiplier divides both the differential and the signed denominator and cancels. `product_eq` gives the resulting symmetric product in the individual root fields. Agreement of the norm differentials on the indexed roots therefore suffices for `product_congr`, even when the shifts differ. `base_eq` combines this calculation with the pinning change and the pullback of the Tate character.

`signed` chooses the tame extensions of the quadratic norm characters and the adapted denominators. For a matching torus split over the inertia fixed field, `signed_normalization` proves the unit conditions and the separate equalities to one for the leading term and the type 3 correction. `signed_corrected` then identifies the corrected explicit product at the shifted exponential with the Lie product. These results concern the root part of the absolute comparison. They do not evaluate the relative cohomological pairing.

The construction uses a spectral norm on the matching field, residue characteristic greater than two and a shift of order dividing a prime-to-residue-characteristic integer. The normalization also requires the diagram period prime to that characteristic. `odd_of_dim` deduces the first inequality from the exponential bound if the matching torus has positive Lie dimension.
