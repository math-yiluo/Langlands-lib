# Vanishing stalks when the nearby stalk vanishes

## Setting

`Λ` is any commutative condensed ring object, `k` any field, and `B` a complex
of `Λ`-modules on a scheme `X` over the end trait `Spec (endRing k)` by `f`. The specialization triangle
`i^* B ⟶ Ψ(B) ⟶ Φ(B) ⟶ i^* B[1]` is the chosen triangle
`chartVanishingTriangle` on the strict chart, and its arithmetic actions are
those of `IsVanishingCyclesAction`. Nothing in this module needs `k` finite or
a particular coefficient ring.

## Use

In the proof of Laumon (1987), Proposition (2.5.3.1), printed pp. 165–167, the
case of the constant input at the target `0'` concerns a global Fourier
transform that is punctual at `0'`, so its nearby cycles there vanish and its
vanishing cycles are the shifted special restriction. This module proves that
mechanism in general: in the specialization triangle, a zero nearby stalk makes
the connecting map from the vanishing stalk to the shifted special stalk
invertible, compatibly with the arithmetic actions.

## Contents

The statements hold at an arbitrary point `y : Spec F ⟶` of the strict
special fibre, with `F` any commutative ring.

`isIso_pointMap_vanishingTriangle_mor₃` applies the triangulated pullback to
`y`. A distinguished triangle with zero second vertex has invertible third
map, and the shift comparison in that map is an isomorphism.
`vanishingToShiftedSpecialStalkIso` is the induced isomorphism of stalk
cohomology in each degree.

`shiftedSemilinear` is a general construction: for an endofunctor `U`
commuting with the shift and a map `a : U Y ⟶ Y`, it is the composite
`U (Y[1]) ≅ (U Y)[1] ⟶ Y[1]`. `mapTriangle_mor₃_comp_shift_map` rewrites
the third map of the image of a triangle under `U`, followed by `a[1]`, as
the image of the third map followed by `shiftedSemilinear U _ a`.
`specialTriangleAction` is the special-fibre action, typed at the first
vertex of the chosen specialization triangle, and
`shiftedSpecialTriangleAction` is its shifted semilinear map.

`vanishingToShiftedSpecial_mapTriangle` is the third square of the
semilinear morphism of specialization triangles given by a compatible
vanishing action. `vanishingToShiftedSpecial_semilinear` rewrites it with
the shifted special action.
`vanishingToShiftedSpecialStalkIso_equivariant` carries this square to stalk
cohomology at any point `y` fixed by the Galois element up to a ring
endomorphism `τ` of `F`, through the point-stalk actions.
