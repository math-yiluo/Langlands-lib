# The norm of split coordinates on rational points

Let `K = inertiaFixedField F`, let `L / K` be a finite Galois intermediate
field in `F^sep`, and let `σ : T_L ≅ 𝔾ₘ^I` be an isomorphism from the base
change of a commutative `K`-group scheme `T` to a split torus. This module
describes the norm on `K`-points of `S = Res_{(I → L)/K} 𝔾ₘ` and the
character-valuation kernel on `T(L)`.

The norm construction is the one used in Kaletha–Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), in the proof of Corollary B.8.7 (printed p. 683,
PDF p. 714). The pointwise formulas here follow from the coefficient
comparison for the Library's Galois norm and the split-coordinate
calculation in `WeilRestrictionSplitNorm`. The
[connected-image proof](../UnramifiedTorusIwahoriConnectedImageProof.md)
gives the source citation and the integral-point application.

## Rational points and the norm

`splitPoint` specializes `pointFromSplitCoordinates`. It applies
`WeilGm.rationalUnitsEquiv` followed by `MulEquiv.piUnits`, then takes the
split-torus point with those coordinates and transports it by `σ⁻¹`.
The coordinates of `MulEquiv.piUnits` are definitionally the maps
`Units.map (Pi.evalMonoidHom (fun _ : I => L) i)`.

`normMap` specializes `splitNormHom`, the composite of `WeilGm.splitWeilHom`
with `GaloisNorm.norm`. For `map_normMap`, the generic calculation first
expresses the inverse of `GaloisNorm.rationalPointsEquiv` in terms of
`rationalCoeffEquiv` and `AffineWeil.basePointsEquiv`. It derives this
expression from `GaloisNorm.rationalPointsEquiv_coeff` by injectivity of
`rationalCoeffEquiv`. The split-Weil calculation
`WeilGm.rationalCoeffEquiv_symm_basePointsEquiv_splitWeilHom` identifies the
result with the point given by the split coordinates. Functoriality on
rational points and `GaloisNorm.norm_rationalPoints` then give the rational
norm of that point. The norm calculation uses the affine and local
finite-type hypotheses required for the affine Weil restriction.

## Character valuations

The split-coordinate point map is surjective, as each of the unit,
coordinate, split-torus and transport maps comes from an equivalence.
For a valuation `v` on `L`,
`WeilGm.map_inv_mem_characterValuationKernel_iff` tests membership of each
image point by valuation one in all coordinates.
`mem_characterValuationKernel_iff_exists_of_splitPoint` uses surjectivity
and this pointwise test to identify the kernel with the image of points
satisfying any predicate equivalent to that coordinate condition.
