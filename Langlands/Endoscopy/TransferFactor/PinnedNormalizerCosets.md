# Identifying the Weyl element from a normalizer coset

`Langlands.Endoscopy.TransferFactor.PinnedNormalizerCosetsStatement` concerns a split
pinning `p` of an affine group scheme $G$ over an infinite field $K$. Write $T$ for
its split maximal torus, $i$ for the inclusion and $W$ for the Weyl group of its root
datum. Assume that a function $n$ from $W$ to the normalizer points acts on the
character lattice as prescribed by each Weyl element.

* If $g\in G(K)$ and $\tau$ is a $K$-automorphism of $T$ such that
  $g i(t) g^{-1}=i(\tau(t))$ for every $t\in T(K)$, then $g=n(w)i(t_0)$ for some
  $w\in W$ and $t_0\in T(K)$.
* Any equality $n(u)i(t)=n(v)i(t')$ implies $u=v$, independently of the choice of
  automorphism in the first assertion.

## Origin

This is the normalizer identification used by Langlands and Shelstad, *On the definition
of transfer factors* (1987), §2.3 and §2.3.3, PDF pp. 11–12
(`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`). There the
points $h^{-1}\sigma(h)$ and $u$ determine Weyl elements by conjugation on the pinned
torus. The formulation here permits arbitrary characteristic and expresses the
conjugation test on rational points. Density of the points of a split torus over an
infinite field upgrades that test to equality of morphisms. The character action of
the normalizer has image the Weyl group and kernel the centralizer, which for this
maximal torus is the torus itself. The module states the resulting coset criterion.
