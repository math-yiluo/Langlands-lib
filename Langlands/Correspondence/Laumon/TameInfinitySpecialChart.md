# The punctured special chart of the tame infinity chart

This module works on the strict special fibre of the tame chart at infinity. This chart has
coordinate `t` over the strict henselization of the target trait.

The strict special chart is the base change of the arithmetic chart to the strict residue point
(`isPullback_tameInfinitySpecialChart`). It is therefore isomorphic to the affine line over the
strict residue field. Under this isomorphism its origin `tameInfinityStrictPoint` becomes the
zero section, since zero sections commute with base change (`AffineSpace.zeroSection_comp_map`)
and the origin is a section of the special projection
(`tameInfinityStrictPoint_comp_structure`).

`mem_tameInfinityPuncturedOpen_of_ne` shows that a point `z` of the strict special chart
different from the origin maps into the open `t ≠ 0` of the arithmetic chart. Otherwise the
coordinate `t` would vanish at the corresponding point of the affine line over the residue field.
That point would then lie on the zero section (`AffineSpace.range_zeroSection`), and `z` would
be the origin, because the spectrum of the residue field has a single point. A private lemma
proves the zero-section step for the base change of the affine line along an arbitrary map of
schemes.

The special fibre of the punctured chart is the base change of the special fibre of the whole
chart along the open immersion. Its range is therefore the preimage of `t ≠ 0`. So
`tameInfinityPuncturedSpecialPoint` lifts the spectrum of any field whose point avoids the origin
to the punctured special chart, and `tameInfinityPuncturedSpecialPoint_comp` states that the lift
composes back to the given map.

Finally, `tameInfinityPuncturedSpecialMap_mem_lisseOpen` shows that the special fibre of the
punctured chart maps into `infiniteFourierLisseSpecialOpen k (gmOpen k)`. This is the open of the
compactified Fourier chart lying over the punctured affine source line. On the punctured chart,
the projection to the source projective line is the affine chart in the coordinate `x = 1/t`.

These are the charts of the projective lines used in Laumon 1987, (2.5.3.1)–(2.5.3.2), printed
pp. 165–167.
