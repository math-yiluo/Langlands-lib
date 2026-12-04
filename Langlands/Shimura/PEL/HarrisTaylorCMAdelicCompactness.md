# Adelic compactness for the complex Harris CM level

The module proves `compactSpace_cmHarrisComplexPoints`: when the central
simple algebra \(A\) is a division algebra, the complex level
`cmHarrisComplexPoints D C U` is compact.

`rationalSimilitudes_connectedReductive`: the rational similitude group
scheme `D.rationalGroupScheme` is connected reductive. Over
\(\mathbb C\) it becomes a product of general linear groups and one
multiplicative group, which is connected reductive, and connected
reductivity descends along \(\mathbb Q\subset\mathbb C\)
(`IsConnectedReductive.of_fieldExtension`). The complex comparison is
stated for an \(E\)-algebra structure on \(F\) compatible with \(A\). The
proof reconstructs such a structure from the centrality of \(F\) in \(A\)
and applies the comparison to the resulting data.

`AlgebraInvolution.SchemeModel.isCentral_splitTorus_divisionSimilitudes`:
for a division algebra, every morphism from a split torus to the
similitude group scheme is central. After composing with the projection
`toAlgebraUnits` to the algebra units it is central by
`isCentral_splitTorus_divisionAlgebraUnits`. The multiplier coordinates
commute, so the original morphism was central.

`hasCompactNormOneRationalCover`: applying
`AdelicSiegelFactors.centralSplitCompactQuotient` to a maximal split
torus, which is central by the previous result, gives a compact set of
representatives for the principal rational orbits on the adelic norm-one
subgroup. This subgroup is cut out by the absolute values of all rational
characters.

The proof of `compactSpace_cmHarrisComplexPoints` maps adelic points to
the complex level through `harrisAdelicHomeomorph` and the quotient
projection. The intrinsic split-centre decomposition writes every adelic
point as a positive central factor times a norm-one point. The central
factor has trivial finite component. Its real component commutes with
the real group, so it lies in the stabilizer \(K_\infty\). Hence removing
this factor does not change the image in the complex level, nor does
multiplication by a principal rational point. Every point of the complex
level is therefore the image of a point in the compact set of norm-one
representatives, and the complex level is compact.

The compact cover is the sufficiency direction of criterion (C) in
Springer, *Reduction theory over global fields* (1994), §2, printed
p. 212 (`springer-1994-reduction-global-fields`, SHA-256
`774f5531200db07140b30ffb8f4adce8cf3a3914ca9f38b796f2a2d24ff18496`).
The projection is the Harris–Taylor double quotient of §III.1, printed
p. 92 (`harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
`5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`).
