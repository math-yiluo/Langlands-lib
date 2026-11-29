# Arithmetic Artin–Schreier sheaves and Weil realization

The theorem `Langlands.Henniart.Laumon.arithmeticArtinSchreierWeilComparison`
proves `ArithmeticArtinSchreierWeilComparisonStatement`. For a finite field
`k`, a prime `ℓ` distinct from its characteristic, an additive character
`ψ : k → ℚ̄_ℓ`, and `a ∈ k`, it identifies the arithmetic character sheaf of
`a x` on the affine line after geometric realization with the condensed
model of `artinSchreier ψ a`. The isomorphism belongs to the category of
condensed Weil objects, so it intertwines the Frobenius structures.

The proof starts from `condensedArtinSchreierSheaf_weil_comparison`, which
compares the images of the two character projectors by intertwining the
translations and scalars on the pushforwards along the Artin–Schreier
cover. The geometric-fibre exchange commutes with pullback in the Weil
category. The coefficient equivalence also commutes with the native Weil
pullback. The proof composes these isomorphisms along the section morphism
of `a x`. The coordinate identity identifies that morphism with
`affineLine.smul k a`, and `artinSchreier_eq_upperStar_image` identifies its
native inverse image with the target sheaf. The uniqueness of the `Fintype`
structure transports the comparison from `Fintype.ofFinite k` to the
instance in the published proposition.

The same pullback comparison along the standard pairing gives
`arithmeticFourierKernelWeilComparisonOnPair`, the equivariant comparison
of the two kernel sheaves on the product line. In the native construction
`artinSchreier ψ 1` is the inverse image of the character image along
multiplication by one. The identity law for pullback identifies it with
that image. Both comparisons use the character sheaves in Laumon (1987),
(1.1.3.2), p. 139, and the kernel pullback in (1.2.1.1), p. 141.
