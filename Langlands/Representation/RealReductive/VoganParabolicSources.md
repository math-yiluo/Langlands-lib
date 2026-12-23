# Compact Cartan sources for both orders of parabolic induction

This module applies `VoganCartan.CartanSource` to the two maps defined by
`VoganNormalizedPull` and `VoganMixedInduction`. It records the images of
their Lie maps by projection conditions. The constructions are consequences
of the definitions of the parabolic pairs, the compact Cartan identifications
in `VoganCuspidalCharacter` and `VoganMixedCharacter`, and the zero Levi
calculation in `VoganDerivedCharacter`.

For a `CuspidalPresentation`, `cuspidalMap` forgets the first coordinate
of a pullback. That coordinate is determined by projecting the second to
the zero Levi. This gives injectivity and `mem_cuspidalMap_range`. On the
section the map is the zero Levi inclusion, as one sees on pure tensors.
The compact algebra of the Borel maps into the local Cartan by the Levi
range equality and hence into the ambient Cartan by the presentation's
inclusion. A tangent vector of a theta-stable parabolic belongs to its
compact algebra because its real representative lies in the Levi, where
pair compatibility applies. This supplies the tangent condition on the
pullback. The Levi section lifts each tangent curve.

For `HasThetaStableData`, `mixedMap` is a composite of subalgebra
inclusions. Its range consists of the elements of the theta-stable
parabolic whose projections lie in the complexified real parabolic, as
expressed by `mem_mixedMap_range`. The compact algebra is included through
the two sections, so its image lies in the Cartan by complex linear extension
of `zeroLevi_mem_compactLie`. Both tangent conditions follow from the two
successive section descriptions of tangent vectors. In both orders, the
compact group identifications preserve units through the subgroup inclusions.
