# Compact bifiniteness of an extracted face coefficient

`FaceRayZeroLeviCompactBifiniteStatement` starts with a compact-bifinite
function and a normalized face expansion whose leading exponents have
nonpositive real part on the chosen open ray. Given a finite separated family
containing the neutral exponents and a degree bound for all their ray
polynomials, the extracted degree coefficient is compact bifinite as a
function on the zero Levi.

The proof takes a basis of actual compact translates of the original
function. Applying `exists_normalizedFaceRay_samples` at each of those compact
pairs yields limits for the whole basis with the same samples and weights.
`ParabolicPair.zeroLeviCompactTranslateLimit` builds a linear map with
compact-bifinite image. The compact factors of the zero Levi commute with
the split samples, so uniqueness of the sample limits gives compact
equivariance and identifies the image of any compact translate with its
extracted coefficient. This gives
the compact translation part of the expansion used in Langlands, *On the
classification of irreducible representations of real algebraic groups*,
§4, equation (4.8).
