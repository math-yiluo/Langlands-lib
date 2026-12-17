# A product integral on an open subgroup

Let $q:U\times G\to Y$ be a proper continuous homomorphism with open image and $U$ compact. The structure `kpJointOpenProduct` records the map and these mapping properties. With probability Haar on $U$ and given Haar measures on $G$ and $Y$, `scale` is the positive factor relating the pushforward of product Haar to Haar on $Y$ restricted to the image.

This construction adapts `KPArchRadial.ProductAssembly` to tests on an open subgroup. The image restriction of $q$ is still proper. The open embedding of the image pulls Haar measure back to Haar measure, so `ProductAssembly.scale_pos` and `ProductAssembly.product_integral` apply there. For a continuous weight $k$ vanishing off the image with $k(q(u,g))=b(g)$ and integrable $b$, `integral` gives

$$
\mathrm{scale}\int_Y k(y)\rho(y)x\,dy
=\int_G b(g)\rho(q(1,g))P x\,dg
$$

for a strongly continuous isometric action on a complex Hilbert space. Here $P$ projects orthogonally onto the vectors fixed by $\rho(q(U,1))$. Indeed, left invariance fixes the compact average, and `RestrictedTensor.fixedProjection_act` shows its projection equals $P x$. Extension of the integral to $Y$ uses the support condition.

For $G$ a finite product of local groups and $b$ a tensor of Schwartz–Bruhat functions, `test_product` identifies the right side with `kpFiniteTestProduct` applied to $P x$. It uses `kpFiniteTestProduct.integral` with the homomorphism obtained from the second factor. Only agreement on the individual coordinate inclusions is required, and the action can be restricted from a larger group. This permits shared central kernels in adelic product decompositions.
