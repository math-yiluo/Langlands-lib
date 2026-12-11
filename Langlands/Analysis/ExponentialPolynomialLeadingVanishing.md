# Vanishing of neutral terms in a decaying expansion

`ExponentialPolynomialLeadingVanishingStatement` concerns an absolutely
convergent polynomial exponential expansion whose sum tends to zero. A finite
family of distinct imaginary frequencies has zero coefficient polynomials if
every other active exponent has real part bounded above by a strictly negative
constant.

The proof separates the finite imaginary sum from the negative tail. The tail
tends to zero by `tendsto_tsum_exponentialPolynomialTail`. If the finite sum
contains a nonzero polynomial, choose one of maximal degree.
`faceRayCoefficientExtraction` recovers its leading coefficient from a finite
set of translated samples. Applying the same extraction to zero with the
negative of the finite sum as the decaying remainder makes the extracted
coefficient zero. This supplies the vanishing argument when comparing real
exponent bounds in the expansions used by Langlands, *On the classification of
irreducible representations of real algebraic groups*, §4, pp. 75–76.
