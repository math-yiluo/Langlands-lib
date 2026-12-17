# The two phases of the extremal coefficient

This is an internal algebraic comparison for the compact chart. Its inputs are two proposed formulas with independent mathematical meanings. It does not compute either the Jacquet integrals or the absolute transfer factor. The conventions are those of the positive upper pinning, the signed antidiagonal $J$ starting with $+1$, right translation, and $\psi_{\mathbb C}(z)=\exp(4\pi i\operatorname{Re}z)$ obtained by trace from $\exp(2\pi i x)$. Use the angular powers $m_i$ of $z/|z|$ in decreasing order, with the embedding characters already included.

## Spectral expression

For the simple interchange of a pair with gap $d=m_i-m_j>0$, the proposed rank-one integral on the compact extremal line and the proposed Whittaker local coefficient, respectively, are

$$G(d)=2\pi/d,\qquad C(d)=G(d)i^d.$$

The first is the value expected from integrating $(1+|z|^2)^{-1-d/2}$ with Euclidean area. Twice this measure multiplies both formulas by two. The second requires the pinned Jacquet integral with the conjugate additive character and the same root measure. With the intertwiner preserving the Whittaker functional the proposed scalar of $\pi(J^{-1})T$ on the minimal type is `jacquetProduct`, the product of $G(d)/C(d)$ over the crossings of the long element. Analytic continuation, evaluation, the direction of the local coefficient and factorization with these representatives are independent spectral obligations. `ratio` cancels the nonzero common factor to obtain $(-i)^d$.

## Geometric expression

For the regular compact ratio in [CompactExtremalRestriction](CompactExtremalRestriction.md), `torusPhase` is the value of the weight on the reference tuple with entries $(-i)^{n-1-2i}$, indexed from zero. Obtaining this multiplier from the Whittaker factor and stable character sum in the same chart $\delta=kJ^{-1}$ is an independent geometric obligation. Its definition makes no use of the rank-one integral.

`exponent_identity` interchanges the two finite sums and counts later and earlier indices to get

$$\sum_{i<j}(m_i-m_j)=\sum_i(n-1-2i)m_i.$$

`phase_identity` multiplies the evaluated ratios and applies this identity. `phase_square` drops the even correction in the exponent of $-1$ and gives $(-1)^{(n-1)\sum_i m_i}$, the central value at $J^2$. The square alone would leave a sign undetermined.

For the two singleton blocks of opposite parity write $m_0-m_1=2k+1$. `mixed_phase` computes the phase as $(-1)^k(-i)$ and its square as $-1$. `mixed_coefficient` verifies the gap bound $24$ by finite computation and applies [coefficient extraction](CompactExtremalCoefficient.md) for $k\ge12$. Under dominance support and the spectral formula at $m$, the cleared spectral coefficient is the displayed imaginary number and the geometric coefficient **before** multiplication by the reference phase is one.
