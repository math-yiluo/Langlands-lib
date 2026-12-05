# The Weil unit and evaluation in tame building descent

For a connected reductive group over an infinite field, smoothness gives
reducedness and the rational points are Zariski dense.
`eq_weilUnit_of_rationalPoints` uses this density to identify a homomorphism
from the group into its Weil restriction from the formula on rational points.
Under `weilRationalPointsEquiv`, that formula is extension of scalars, by
`WeilGaloisFixedPoints.rationalPointsEquiv_unit`.

`baseChange_weilUnit_comp_evaluation` identifies the base change of the Weil
unit followed by evaluation with the identity of the base-changed group.
The proof uses the Weil adjunction for the identity of the base-changed group.
`weilRationalPointsEquiv_weilLiftHom` gives the rational-point formula for its
transpose, so `eq_weilUnit_of_rationalPoints` identifies the transpose with the
unit. The composite is the identity by `weilLiftHom_evaluation`.

`isCentralSplitToriCentral_baseChange_weilUnit` shows that after extending
scalars to a field `K`, the unit sends every split central torus of the
base-changed group into the centre of the base-changed Weil restriction. For
an affine test `K`-algebra `R`, the Weil comparison uses the tensor algebra
`l ⊗[F] R`, with `K` acting through the right tensor inclusion. The point map
of the unit extends a point of the original group along that inclusion.
The extended point of a central split torus commutes with all points of the
original group over the tensor algebra. The multiplicative point comparison
transfers commutation to points of the Weil restriction. Applying this argument
to the projections of the affine product of the torus and the restricted group
gives the universal commutation identity and hence scheme-theoretic centrality.

These are consequences of the Weil adjunction in §9.11 of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), applied to the fixed-point
inclusion in the proof of Theorem 12.9.2 (printed p. 464, PDF p. 495).
Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`.
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The book is read with the authors' *Corrections and additions* of
1 November 2024, literature ID `kaletha-prasad-2024-corrections`,
SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
