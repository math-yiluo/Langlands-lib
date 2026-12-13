# Integral duality in a virtual frame

Let $B$ be an abelian scheme over a field of characteristic $p$, with a dual witness and the Dieudonné data of `VirtualDieudonne`. Write $G$ for its $p$-divisible group and $G_d$ for that of its dual. Given an isomorphism $i:G_d\simeq G^D$, `VirtualDatum.weilDualLift` is the composite

$$
\operatorname{Hom}_{W(k)}(M(G),W(k)) \xrightarrow{\Delta_G^{-1}}
 M(G^D) \xrightarrow{M(i)} M(G_d).
$$

Here $M$ denotes contravariant realization and $\Delta_G$ the supplied natural Cartier duality equivalence. Functoriality applied to the two compositions of $i$ and its inverse proves that the second arrow is invertible. This construction packages the integral vector in the last clause of `IsVirtualFrame`.

If `IsWeilDual` holds, `IsWeilDual.map` identifies the dual abelian endomorphism with the Cartier transpose through $i$. At each level, evaluate the represented character on the identity point of the dual abelian torsion scheme. Compatibility with precomposition and `dualTorsionCharacter_dualMap` give the equality of characters. The two descriptions of the torsion maps agree after composition with the kernel inclusions. Since the representing comparison is an isomorphism, the level maps agree. This uses all test schemes and works at non-étale levels.

Applying contravariant realization and naturality of $\Delta_G$ gives `weilDualLift_comp`. Lifting a functional precomposed with the realization of an endomorphism amounts to applying the realization of its abelian dual to the lifted functional.
