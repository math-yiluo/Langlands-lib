# Realization and evaluation of relative frames

This construction develops the comparison of pairs with the reference pair
on the open curve of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.15, p. 84. It uses the abstract `RegularAction` and `LocallyRelated`
conditions of `FrameSheaf` over a general base.

`DiscProduct.FrameModel` consists of a scheme torsor $R$ under $H$ representing
the sheaf of field-preserving frames from $P$ to $Q$, with an equivariant
representing correspondence. `RegularAction.hasModel` applies
`PresheafTorsor.Fppf.representabilityStatement` to the relative frame torsor
and realizes the action on the representing scheme. Here $H$ is affine, flat
and locally of finite presentation.

For any model, `eval` applies a frame to a point of the reference bundle.
It preserves fields, intertwines the structure group action, and is invariant
when $H$ translates the frame and the reference point at the same time.
`existsUnique_hom` characterizes maps of $H$-torsors into $R$ by rules on
points with these properties and naturality in the test scheme. For existence,
represent the rule as a family over the source torsor. Evaluating on all
points proves equivariance and uniqueness.

`evaluation` is the resulting morphism from the product of $R$ with the
reference bundle to the target bundle. Pairing with the first projection
gives an isomorphism by the bijectivity of each frame on every test.
`FrameModel.twist` therefore exhibits the target bundle as the contracted
product with the reference bundle. The field identity is `FrameModel.field`.
