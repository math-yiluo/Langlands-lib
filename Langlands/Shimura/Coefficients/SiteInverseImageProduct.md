# The product-sheaf comparison for a continuous functor of sites

For a continuous functor `F` preserving binary products, direct image of
sections on `F(Y) × F(U)` agrees with sections of the direct image on
`Y × U`. The isomorphism `directImageProductIso` uses the binary-product
comparison of `F`. Its naturality in `Y` gives compatibility with
changing the cover and acting by deck transformations.

Given a left adjoint to this direct image, `inverseImageProductMap`
is adjoint to the unit on the coefficient sheaf followed by the
product-sheaf comparison. The adjunction identities and naturality of
the product comparison show that this map commutes with coefficient
and cover morphisms. This construction generalizes the map in
`EtaleInverseImageAssociated` from geometric base change to continuous
functors preserving binary products.

When `F` takes a terminal object to a terminal object, evaluating direct
image there is evaluation at the image terminal object. Both constant
sheaf functors in `inverseImageConstantIso` are left adjoint to that same
evaluation functor after composing the source functor with inverse image.
