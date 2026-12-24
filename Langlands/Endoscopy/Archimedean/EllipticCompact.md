# Compact detection of elliptic parameters

`EllipticCompactStatement` is a finiteness assertion used in passing from compact types to spectral support in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1), p. 461. It isolates detection in the ambient induced representation. The assertion makes no identification of its indices with infinitesimal characters.

Let $R$ be a linear real reductive group of inner type with maximal compact subgroup $K$. For a twisted space with a point $\delta$, suppose that its adjoint action intertwines the exponential with a Lie automorphism preserving the split centre, and that some positive power acts trivially on the group centre. Take a unitary $\omega$ and an `EllipticSection` relative to $P_0$, with representatives $p_i$ at trivial fixed split central character, modulo conjugacy and phase.

Fix any continuous matrix representation $\tau$ of $K$. Only finitely many indices $i$ satisfy the following condition. There is a parabolic pair $P$ with full Levi equal to that of $p_i$ and a complex exponent $\nu$ for which

$$
\operatorname{Hom}_K\bigl(\tau,\operatorname{Ind}_P^G(\sigma_i\otimes e^\nu)\bigr)\ne 0,
$$

where $\sigma_i$ is the restriction of the full inducing representation to the zero Levi, and induction is normalized. The finite set works simultaneously for all choices of $P$ and $\nu$.

The ingredients are the compact Frobenius bound, finiteness of discrete series detected on the zero Levi, finiteness of semistandard split parts, and the bound on elliptic indices with a fixed restricted representation.
