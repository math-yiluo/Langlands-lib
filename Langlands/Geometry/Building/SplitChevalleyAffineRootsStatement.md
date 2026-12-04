# Affine roots at the split Chevalley point

`SplitChevalleyAffineRootsStatement` describes the ordinary affine roots in
the apartment of a split pinning. The input consists of a field `k`, an affine
group scheme `G` over `k` with a split pinning, a Chevalley model of that
pinning, and an additive valuation `ω` of `k` with values in `WithTop ℝ`. The
extended range of `ω`, including the value `⊤` at zero, has at least three
elements. The function `order` gives the finite real values of `ω` on `kˣ`.

The apartment and its point are the ones constructed by
`SplitPinning.chevalleyApartment` and `SplitPinning.chevalleyApartmentOrigin`
from these data. The statement has two assertions.

* An affine functional on the apartment is an ordinary affine root exactly
  when its linear part is a root and its value at the unadjusted Chevalley
  point is `ω(x)` for some nonzero `x` in `k`.
* Every ordinary affine-root hyperplane is parallel to an ordinary
  affine-root hyperplane through this point, that is, the point satisfies
  `AffineRootSystem.IsSpecialPoint` for the ordinary affine roots.

Thus, for each root, the levels at this point form the value group
`ω(kˣ)`. When `ω` is normalized by `ω(kˣ) = ℤ`, every integer occurs.

This is the split specialization of the valuation formula in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach*, Construction 6.1.17 and Proposition
6.1.19. The affine-root assertion uses the ordinary root criterion of
Definition 6.3.4 and §6.3.14. The specialness assertion is the conclusion of
Proposition 6.4.11 of the same book.
