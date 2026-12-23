# The pinned twist on restricted GL

Let $E/F$ be a finite extension of fields, and let $\sigma$ be an
$F$-algebra automorphism of $E$ with $\sigma^2=1$. The unitary case of
the matrix twist `glTwist` first applies $\sigma$ to all entries and then
applies the pinned inverse transpose. This module constructs that action
on the $F$-group scheme $\operatorname{Res}_{E/F}\mathrm{GL}_n$.

In `PrincipalCuts.RestrictedGL`, `restrictPinned` restricts the two maps
of `SplitGL.pinned` along $E/F$. Functoriality of `AffineWeil.map` gives
the inverse identities. The composite `pinned` first applies the
coefficient isomorphism `iso` from `AubertCoefficients` and then
`restrictPinned`.

`rationalMatrix` passes from rational sections to points with coefficients
in the base field and applies `baseMatrix`. Under this multiplicative
bijection the coefficient map is `entrywiseAut` by `baseMatrix_hom` and
naturality of `rationalCoeffEquiv`. For the other factor, the proof
compares matrix coordinates on split GL by evaluating each entry.
Consequently `rationalMatrix` also equals the rational Weil comparison
followed by the split rational matrix coordinates. The naturality theorem
`AffineWeil.rationalPointsEquiv_map` and `SplitGL.matrix_pinned` now give
the signed inverse transpose. Combining the two computations gives
`rationalMatrix_twist` for the composite. This works for any such
extension and automorphism, including a quadratic extension with its
nontrivial automorphism.
