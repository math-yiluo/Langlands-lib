# Étaleness of the integral product

`IntegralIsogeny.etale` proves that an isogeny between smooth group schemes over an affine base is étale if its kernel has an invertible exponent. The kernel is finite over the base, hence affine. The Library's `formallyUnramified_of_invertible_exponent` applies to it. The kernel pair identifies the pullback of the isogeny along itself with projection from the product of the source and the kernel. This projection is formally unramified, and the property descends along the faithfully flat quasi-compact isogeny. The map is flat and locally of finite presentation by the isogeny and smoothness hypotheses, so it is étale.

`RationalLie.cover_dimension_lt` uses the injective differential of the cover into the generic group in characteristic zero. Testing the Waldspurger bound on the empty split torus gives the dimension inequality for the ambient Lie algebra and therefore for the covering Lie algebra.

`RationalLie.cover_product_etale` applies the generic and integral exponent lemmas to these models. The exponent is prime to the residue characteristic by the dimension inequality and thus a unit of the valuation ring. The product source and target are smooth by reductivity, so the étale criterion applies.
