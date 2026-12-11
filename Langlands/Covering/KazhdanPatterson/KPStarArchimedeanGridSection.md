# Induced sections in the archimedean grid kernels

`KPStarArchimedeanGridSectionStatement` treats a section averaged over a compact
star quotient with a finite invariant measure. Its right translates are smooth
Borel-induced sections for the power-center character. Flat deformation gives
a smooth Borel-induced section for the twisted power-center character at each
parameter.

The averaging theorem gives archimedean smoothness. The source's finite level
passes to its average by right invariance, and smoothness together with finite
level gives continuity. The star inducing law restricts to the power center
because the star character extends the original character there. Right
translation preserves these properties.

`flatBorelFamily_mem_kpPowerCenterInducedFunctions` computes the twist using
left multiplication of an Iwasawa diagonal. On the power center it acquires
the height character of the multiplying diagonal. The upper-unipotent law
is preserved because the upper-unipotent multiplier has unit diagonal.

The archimedean grid kernel itself is the flat family of the translate by
the finite grid lift, evaluated at the purely archimedean argument. Thus its
height is the height of that argument.
