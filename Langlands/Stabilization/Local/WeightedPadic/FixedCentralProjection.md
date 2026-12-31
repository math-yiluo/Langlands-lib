# Projection to fixed central directions

Let $i:T\to G$ be a maximal split torus of a connected reductive group. Suppose the twist $\theta$ followed by an inner automorphism preserves this torus and acts there by $\sigma$. Assume a positive integer $d$ is a period for pullback by $\theta$ on rational characters of $G$.

Write $E$ for evaluation of the restricted characters on the real cocharacter space $V$ of $T$, and $C$ for the common kernel of the relative roots. `FixedCentralProjectionStatement` gives a linear map $P$ from additive real functionals on the rational characters to $V$. Its values are in $C^\sigma$ and satisfy

$$d E(P\ell)(\chi)=\sum_{j=0}^{d-1}\ell((\theta^*)^j\chi).$$

In particular $E(P\ell)$ agrees with $\ell$ on fixed characters. The map $PE$ restricts to the identity on $C^\sigma$.

For a fixed $x\in V^\sigma$, vanishing of $E(x)$ on fixed characters is equivalent to orthogonality of $x$ to $C^\sigma$ in any Euclidean coordinates invariant under the rational normalizer. This is a derived comparison for the fixed height coordinates used in parabolic descent. The full orbit formula also permits testing a functional on characters that need not be individually fixed.
