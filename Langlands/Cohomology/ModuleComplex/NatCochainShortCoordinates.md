# Coordinates of cycles and classes from a short-complex comparison

A positive degree of a nonnegative cochain complex of modules can be
computed from its three adjacent terms. Given an isomorphism from this
short complex to another short complex \(S\), the cycle comparison maps
to the actual kernel of the second map of \(S\). The homology comparison
maps to the quotient of this kernel by the image of the first map.

The middle term of the short-complex isomorphism gives the value on
cycles, as expressed by `cochainShortCyclesIso_hom_i` and its inverse
formula. Naturality of the homology projection gives
`cochainShortHomologyIso_homologyπ`, which computes the homology
comparison on the class of each cycle.
