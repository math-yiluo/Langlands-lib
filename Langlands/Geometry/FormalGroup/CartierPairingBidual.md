# The length inequality from Cartier biduality

Let $T$ be a finite commutative group scheme killed by a power of $p$ over a perfect field $k$ of characteristic $p$. Write $A(T)$ for its coordinate Hopf algebra, $M(T)$ for the primitive Witt covectors, and $T^D$ for the Cartier dual. The module supplies `primitiveBidual`, a $W(k)$-linear injection
$$
M(T^{DD}) \longrightarrow M(T).
$$

Full faithfulness of the Hopf spectrum functor lifts the coordinate comparison of $T^D$ to an isomorphism $A(T)^* \cong A(T^D)$. Apply its analogue for $T^D$ in the inverse direction, then transpose the first isomorphism and apply inverse finite Hopf biduality. This gives the coefficient map
$$
A(T^{DD}) \longrightarrow A(T^D)^* \longrightarrow A(T)^{**} \longrightarrow A(T).
$$
The first map has a left inverse, the second is injective by evaluation on preimages, and the third is an equivalence. Functoriality of primitive covectors preserves the resulting injection.

## Applying the comparison twice

Assume `HasInjectiveComparison`. Set $N=M(T^D)$, $W=W(k)$, $K=\operatorname{Frac}(W)$ and let $C$ denote eventually zero Witt covectors of $k$. The module $N$ has finite length and is torsion since a power of $p$ kills the group. The torsion embedding and the perfect field coefficient isomorphism give the first two arrows in
$$
N \hookrightarrow \operatorname{Hom}_W(N,K/W)
\simeq \operatorname{Hom}_W(N,C)
\hookrightarrow M(T^{DD}) \hookrightarrow M(T).
$$
The third arrow is the comparison for $T^D$ and the fourth is `primitiveBidual`. Monotonicity of length proves `dual_length_le`. Thus when affine point reconstruction holds, `seriesComparison` supplies the injection and `pairingReduction` makes the comparison for $T$ bijective and produces the natural perfect pairing with its two operator identities. This proves `pairing_of_reconstruction`.

This length argument is a deduction from finite Hopf biduality and the primitive covector comparison. Its purpose is the Cartier pairing of Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III §5.2, pp. 155–157.
