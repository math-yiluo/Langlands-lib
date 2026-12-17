# The finite kernel on geometric Picard points

Let $K$ be algebraically closed and let $R=K[[t]]$ with fraction field $F=K((t))$. Let $G$ be a smooth affine commutative group scheme over $R$ with connected generic fibre. Suppose its relative identity component is given by $i:H\to G$, with $H$ also smooth, affine and commutative. Write $S=G_K$ for the fibre at $t=0$. For $J=G,H$, write $P_J(K)$ for the group of isomorphism classes of $J$-torsors on the disc framed over the punctured disc. Its multiplication comes from the contracted product in `Picard.functorOfTwists`, using any proof of `TwistedTorsorStatement`.

`NeutralCosetsStatement` asserts an exact sequence of groups

$$1\longrightarrow S(K)/S^0(K)\xrightarrow{\delta}P_H(K)\xrightarrow{p}P_G(K)\longrightarrow 1.$$

The first group is `RationalComponentQuotient S` and is finite. The map $p$ extends the structure group by $i$. Reduction to the component quotient is surjective, and $i$ is bijective on loops over $K$. To compute $\delta$, lift a component to a section of $G$ over $R$, restrict it to $F$, take its unique preimage in $H(F)$, then use this loop to frame the trivial $H$-torsor. `sectionPositive` identifies sections with positive loops using the identity of the base disc with the disc evaluated at $K$.

This is the geometric point calculation underlying Ngô, §3.9.1. The connected components of the Picard functors require a separate topological comparison.
