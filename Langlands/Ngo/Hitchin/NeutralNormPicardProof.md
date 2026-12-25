# The marked component and its normalized Picard model

`neutralNormPicard` specializes the two geometric premises to the
normalized fixed group of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§4.8–4.9.

First `FiniteEtaleSections.embed` takes the underlying homomorphisms of
the natural equivalences on all test schemes. Their injectivity gives
`SectionsEmbedInFiniteEtale`. For an induced action with a neutral norm,
`normalizedPicardOfNeutralNorm` obtains an ordinary model by applying
`UnframedPicardPremise` to this injection. It then applies the separate
`NeutralNormPropernessPremise` to that model.

On the geometric curve, smoothness of relative dimension one, properness
and geometric connectedness follow by base change. The marked component
has the specified projection and deck action. Its fixed group has finite
étale sections by `SplitComponent.fixedGroup_finiteEtaleSections` using
finiteness and formal unramifiedness of the fixed torus. Apply the preceding
result with this deck action and the cameral representation restricted to
the component stabilizer. This last identification is definitional.
