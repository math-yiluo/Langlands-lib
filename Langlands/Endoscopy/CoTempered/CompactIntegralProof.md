# Proof of the common integral line criterion

`MainDiagram.compactIntegral` constructs the line for the integral
comparison of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Theorem 6.5.1,
Step 3, pp. 115–116.

Use `Raw.unscale` on the whole parameter line. At a point of the open
region where both multipliers are nonzero, transport the maximal component
back to the model for the outer integral. Apply it to a section by first
using the inverse source identification. Move the inverse scalar through
the target identification. The maximal normalization equation cancels
the scalar and leaves the outer integral of the original section. The
same calculation with the bottom component gives the refined integral.
Extensionality gives both equalities of intertwining maps. The supplied
compatibilities of the two inclusions thus give `Raw.Convergent` with
unchanged measures.

`chamberNormalization` gives simultaneous nonvanishing on a punctured
neighborhood of each point. Intersect with the open region to obtain the
first conclusion, then choose a point there for the chamber of the line.
`compactCoefficients` gives regularity for the normalized composites.
Use `chamberNormalization` once more to pass this regularity to the raw
pair and obtain both multiplication equations near zero. Together with
the given measure identities these are all the fields of `IntegralLine`.
