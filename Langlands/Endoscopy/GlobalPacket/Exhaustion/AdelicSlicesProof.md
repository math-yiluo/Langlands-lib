# Transporting product approximation across the adelic splitting

`splitAtPlace` identifies the local group times the subgroup with trivial coordinate at the specified place with the adelic group. The two inclusions commute, as is seen in each coordinate. The inverse has the local projection and `awayPart` as components.

`adelicSlices` pulls back the continuous function along this homeomorphism. The inverse image of its compact support is compact. Apply `SliceL1Statement` using the two Haar measures. Pulling an approximant back along the inverse transports each product generator to `sliceProduct`, since combining the local coordinate of one point with the complementary coordinates of another gives their splice. Induction on the linear span preserves this membership.

The image of the product measure is Haar. Write the ambient measure as $c$ times this image measure by uniqueness up to scale. Changing variables in the integral of the error multiplies the product error by $c$. Choosing the product tolerance $ε/(c+1)$ gives the required strict ambient bound.
