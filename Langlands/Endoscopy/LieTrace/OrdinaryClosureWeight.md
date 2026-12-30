# Ordinary class weights under a change of separable closure

An ordinary diagram and a local Lie family may use different separable closures of the same nonarchimedean local field $F$. View them as a tower $F\to K\to L$ via a chosen $F$-isomorphism. In the notation of `Weighted.GeometricLie`, let $M$ be affine and locally of finite type over $F$, let $x$ be a rational Lie element, and let $j:T\to M$ represent its centralizer, with $T$ an affine torus. Choose representatives of the rational classes based at $x$ over each closure. Suppose classes $a$ over $K$ and $b$ over $L$ have rational endpoints in the same $M(F)$-orbit.

`GeometricLie.classWeight_tower` compares the weights for class maps satisfying `IsTorusClassMap` over their respective closures. For fixed dual points $\kappa$ over $K$ and $\kappa'$ over $L$ such that $\kappa'(\nu_L)=\kappa(\nu)$ for every cocharacter $\nu$ over $K$, it gives

$$\operatorname{classWeight}_L(\kappa',b)=\operatorname{classWeight}_K(\kappa,a).$$

## Transport of classes

For Galois coefficient fields in a tower, `towerTransporter` extends a transporter $g$ over $K$ to $L$. Naturality of the adjoint action gives the same rational endpoint. For $\sigma\in\operatorname{Gal}(L/F)$, the extension of the centralizer cocycle at $\sigma|_K$ maps under $j$ to $g_L^{-1}\sigma(g_L)$. The monomorphism representing the centralizer thus identifies it with the cocycle of the extended transporter. `classInvariant_tower` uses the rational orbit criterion and `classInvariant_repr` to pass this equality to classes for the chosen representatives.

## Transport of evaluations

For a common Galois field $P$ between $F$ and $K$, `ScalarTorusCup.ofTower` compares the geometric points by extension, the Galois groups by restriction and the lattice over $P$ by the identity. Restriction to $P$ is transitive, and extension of points through $K$ agrees with direct extension. These are the compatibility conditions for the comparison of cups.

For the weight equality, choose a finite Galois splitting field $P$ of $T$ inside $K$. The hypothesis on dual points gives the required equality on cocharacters over $P$ by `Cover.towerExtension_towerExtension`. Now `ScalarTorusCup.value` applies with base extension $F/F$. Its exponent is $[F:F]=1$, giving the equality of weights.
