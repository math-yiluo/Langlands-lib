# Projecting the relative invariant to the torus

Langlands and Shelstad, *On the definition of transfer factors*, §3.4,
use a conjugator in the simply connected cover for the relative invariant.
This module describes the image in $H^1(F,T)$ using only a transporter in
$G$. The definitions work with a coefficient extension $K/F$ and locally
constant cocycles for its automorphism group.

For $i:T\to G$ and rational points $\gamma_T,\gamma_G$,
`IsTorusTransporterClass` asks for a geometric point $g$ satisfying
$g i(\gamma_T)g^{-1}=\gamma_G$ and a representative $z$ satisfying
$i(z_\sigma)=g^{-1}\sigma(g)$. With $h$ as in `IsInvariantCocycle`,
write $\pi$ for the map from the cover to $G$. The correct transporter
is $g=\pi(h)^{-1}$. In particular

$$g^{-1}\sigma(g)=\pi\big(h\sigma(h)^{-1}\big).$$

`scTorusPoints_square` applies the defining pullback equation for the
preimage torus to geometric points. `IsInvariantClass.toTorus` uses this
equation and Galois equivariance to show that the displayed cocycle is
the image under `torusH1Map` of the original class.

`IsTorusTransporterClass.unique` assumes injectivity on geometric points
and that every element centralizing $i(\gamma_T)$ comes from $T(K)$.
For transporters $g,g'$ the element $g^{-1}g'$ centralizes the base point.
Writing it as $i(t)$ shows that the corresponding cocycles differ by
$z'_\sigma=t^{-1}z_\sigma\sigma(t)$, so the classes agree. The conclusion
concerns the classes in $H^1(F,T)$ only.
