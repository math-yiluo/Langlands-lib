# Betti cohomology on the translated ball cover

The module identifies the Harris CM Betti sheaf and its complexified cohomology using the
translated ball cover of `cmHarrisComplexPoints D C U`. The underlying space is the double
quotient in Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*
(2001), §III.1, p. 92.

The map of the cover to `X × G_f` restricts over every open set of the level space to an open
quotient map. The lifted sections on the translated ball cover are equivariant locally constant
functions with the rational action on their coefficients. Points with the same image in
`X × G_f` are related by a change of frame with trivial rational and finite level components.
A section is therefore constant on these fibres. It descends to a locally constant function by
openness of the quotient map. Given a rational and finite relation downstairs, lifting it by a
change of frame proves equivariance of the descended function. Pullback and descent are inverse
over every open set, giving `cmHarrisFullLocalSystemIso` after the presheaf identification of
`HarrisTaylorCMBettiSheafSections`.

The coefficient space over `ℂ` is the space of complex-valued functions on a basis index
of `W`. The rational action is given by the matrices of the coefficient representation.
As a `K`-module, the complex coefficient sheaf identifies with the sheaf of locally finite
families indexed by a `K`-basis of `ℂ`. The identification applies the coordinate equivalence
`coefficientCoordinates` to equivariant sections and uses openness, surjectivity and the
labelled orbit property of the cover. The map from each summand is the coefficient inclusion
followed by multiplication by the corresponding basis scalar.

For division data, the level space is compact Hausdorff and the translated ball form complex
is an acyclic resolution. Applying `CompactScalarExtensionMap.baseChangeEquiv` to this
resolution and the coefficient decomposition gives `cmHarrisFullComplexBettiDeRhamEquiv`,
from `ℂ ⊗[K] Hⁿ(Sh_U(ℂ), 𝒲)` to degree-`n` homology of the global form complex.
