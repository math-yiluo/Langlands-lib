# Proof of the central height formula

`centralHeight` proves `CentralHeightStatement`, the compatibility of the
central embedding with localization and heights behind the central
translation condition of Arthur, *A stable trace formula I. General
expansions*, §§1 and 4. The four conjuncts are the private lemmas
`local_embed`, `height_embed`, `adelic_mem` and `finite_mem` in the
namespace `GlobalCentralTorus`.

**Localization of the central embedding** (`local_embed`). Compose the
local embedding with the inverse of the component identification. By
`GlobalCentralTorus.localizes` this is the inverse identification of the
torus followed by base change of the global embedding. Pass to rational
points. Naturality of the comparison with coefficient points
(`GaloisPointComparison.baseChangeCoeffEquiv_map`) and of extension to the
completion (`affinePointsTarget_naturality`) then give the equality in the
points over the completion.

**The finite-product formula** (`height_at_place`, `height_embed`). First
fix one place `v`. By `characterLog_map`, the image of the logarithm of the
torus point inserted at `v` under the map on character duals is the
logarithm of its adelic image under the embedding. That adelic image is the
insertion at `v` of the localized point. To see this, compare both sides at
every place with `ext_atPlace` and `atPlace_map`: at `v` the localization
identity above applies, and at the other places both coordinates are the
identity. Summing over the finite set `V` (`toAdd_prod`) and using
linearity of `realCharacterDualMap` gives the height of the embedded tuple.

**Membership in the height domains** (`adelic_mem`, `finite_mem`). For the
adelic assertion, `characterLog_map` shows that the character logarithm of
the torus point is a witness in the range of the map on character duals.
For a tuple `j` of local indices, `domain` uses the global index chosen from
`G.onto V j`, the surjectivity of `G.indices V`. For every global index `i`
with `G.indices V i = j`, the torus height is a range witness by the
finite-product formula; apply this to the chosen index. The argument needs
no uniqueness of the global lift.
