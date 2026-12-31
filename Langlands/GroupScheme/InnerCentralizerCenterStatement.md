# Centers of corresponding centralizers under an inner twist

`Langlands.GroupScheme.InnerCentralizerCenterStatement` concerns affine groups $G,H$ locally of finite type over a field $K$. Let $\nu:T\to G$ and $m:T\to H$ be homomorphisms from a commutative group scheme. Suppose $i:M\to G$ and $j:N\to H$ represent their centralizers, with centers represented by $z:Z\to M$ and $w:W\to N$. Assume $Z$ is affine.

Take a local group isomorphism $\varphi$ over a finite Galois extension $L/K$ carrying $\nu$ to $m$ on every relative test. For each Galois automorphism suppose that the conjugate family is obtained from $\varphi$ by precomposition with conjugation by an $L$-point of the centralizer of $\nu$. Concretely, at every cover point $a$ the map for $a\sigma^*$ is the map for $a$ applied after this conjugation pulled back along $a$.

Then there is a local isomorphism $\psi$ from $M$ to $N$ over the same cover and an isomorphism $d:Z\to W$ **over $K$**. On every relative test, $j\psi=\varphi i$ and $\psi z=wd$. The two maps $iz$ and $jwd$ from $Z$ therefore give equal pullbacks of the ambient Killing pairings on $\operatorname{Lie}(Z)$, including mixed evaluations. The assertion does not require the forms to be nondegenerate.

This is an internal step for the common summand of `KottwitzKillingAssemblyStatement`. In the application to cocharacters, the discrepancy hypothesis is the centralizer condition in `InnerCocharacterTransferStatement`. It ensures that conjugation acts trivially on the center. The statement assumes the representing groups and the local isomorphism, and makes no assertion that these centers alone account for the entire zero weight spaces.
