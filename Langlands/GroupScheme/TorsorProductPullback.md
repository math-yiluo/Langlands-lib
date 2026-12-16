# Pullback of contracted products

`ContractedProduct.pullback` pulls back a contracted product of left
torsors along an arbitrary morphism of schemes. The representative
map includes the comparison between the product of the pullbacks and
the pullback of the product. The adjunction for pullback identifies
the two equivariance conditions with the original ones on points.
Pullback preserves the isomorphism obtained by pairing the
representative map with the first projection.

`ContractedProduct.changeGroup` transports both factors and the
product along an isomorphism of group schemes, keeping the same
representative map. This supplies the transport needed for iterated
base changes in the local Picard functor of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.3.
