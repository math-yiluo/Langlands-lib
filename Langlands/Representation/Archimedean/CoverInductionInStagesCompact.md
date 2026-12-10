# Induction in stages in the compact picture

Bernstein and Krötz use induction in stages to present the general parabolic
family as a quotient of a minimal principal series family. This module derives
parameter independence of the induced map on compact pictures from the compact
restriction formula for a minimal refinement. See *Smooth Fréchet
Globalizations of Harish-Chandra Modules*, §11.3, the proof of Theorem 11.5
preceding Theorem 11.6 in arXiv:0812.1684v3.

At an ambient compact point \(k\), two sections with equal compact restrictions
restrict along the translated Levi to sections with equal restrictions to its
lifted maximal compact subgroup. Indeed, the product of \(k\) with any point
of that subgroup is still in the ambient lifted maximal compact. The translated
restrictions are sections of the same normalized induction at the fixed Levi
parameter. Minimal Iwasawa decomposition makes their compact restrictions
injective, so their images under the Levi intertwiner agree.

The linear map `refinedLeviCompactMap` uses the unique zero-parameter source
section of each compact vector, twists it to the refinement parameter lying
over ambient parameter zero, and applies the induced Levi map. Restriction to
the compact subgroup gives a target compact vector.
`refinedLeviCompactMap_realizes` identifies this vector with the restriction of
the induced Levi map at every ambient parameter.
