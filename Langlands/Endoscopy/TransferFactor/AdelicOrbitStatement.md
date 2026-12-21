# Comparison of the single-torus classes

`Langlands.Endoscopy.TransferFactor.Global.AdelicOrbitStatement` isolates the
cohomological assertions used for Lemma 6.3.B of Langlands and Shelstad,
*On the definition of transfer factors*, §6.3, after (6.3.1),
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`.
The formulation by a kernel of torus cohomology comes from Kottwitz, *Stable
trace formula: elliptic singular terms*, §§6.4–6.6, especially (6.4.1) and
(6.6.1), `kottwitz-1986-elliptic-singular-terms`, SHA-256
`149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`.
This is an intermediate statement derived from the cochain construction.

For $K=\overline F$ and $B=K\otimes_F\mathbb A_F$, assume `IsAdelicTwist`
and the pointwise `OrbitGeometry` of the prescribed torus image. The statement
asserts the following.

1. Every conjugacy witness in `IsAdelicImageAt` gives rise to existence of a
   class $y$ satisfying `HasMuT`.
2. For a rational element giving such an image, the identity class is a witness.
3. The image criterion is preserved under $G(\mathbb A_F)$-conjugacy.
4. For any two classes $y,y'$ at $\delta,x\delta x^{-1}$ with the same torus
   point, $y'y^{-1}$ is a variation, in the sense of
   `Stabilization.Elliptic.IsTorusVariation`. This is the image modulo diagonal
   points of a cocycle of $T_{sc}(B)$ that becomes a coboundary in $T(B)$.
   For conjugators $h,h'$ the comparison element in $T(B)$ has image
   $h'\psi(x)h^{-1}$, with the cover maps understood. This explains the
   direction of the quotient. The statement makes no ellipticity assumption.
5. For a second torus point satisfying `OrbitGeometry`, `OrbitTransport`
   carries a class at the first point to one at the second by `mapAdeleH1`
   along the indicated isomorphism. The comparison uses conjugation by a
   diagonal element of the cover.

The first assertion is existential. Neither uniqueness of a class nor a
pairing formula is asserted in this module.
