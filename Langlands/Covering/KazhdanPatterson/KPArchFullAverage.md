# Compact averaging at all infinite places

For the standard infinite compact subgroup $H$ of the infinite adelic linear group of rank two, `fullAverage` sends a smooth compactly supported kernel $f$ to
$$
 g \longmapsto \int_{H\times H} f(k^{-1} g l)\,d(k,l)
$$
with Haar probability. This construction uses `translatedAverage` for smoothness and compact support. Left invariance of the probability gives both translation invariances of the result. In completion coordinates, `fullAverage_spherical` therefore gives a joint spherical test, including for kernels coupling different places.

`integral_fullAverage_mul` shows that the average pairs with a continuous bi-invariant coefficient just as $f$ does. For Fubini, the supports of the translates lie in $H\operatorname{supp}(f)H^{-1}$ with closed support. Left multiplication preserves Haar measure, and right multiplication by an element of the compact subgroup also preserves it.

For a unitary representation, the matrix coefficient between vectors projected to a closed subspace fixed by $H$ is bi-invariant. Applying the pairing identity to these coefficients proves equality of the integrated operators compressed to the subspace. `fullAverage_signed_ambient` combines this observation with `signedKernel_ambient` on the ordinary spherical subspace. Thus the signed sum of the two compressed squares is realized by the compression of the fully averaged signed kernel.
