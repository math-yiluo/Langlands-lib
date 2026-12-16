# Restricting packet characters in parabolic induction

The first reduction of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §5.2, pp. 98–99](https://arxiv.org/abs/2410.13504v3) relates the constituents of tempered induction to restriction of the internal packet character. `PairedPacket.Branching` describes the corresponding weighted identity at the level of formal characters. Write $L$ for the inducing packet, $P$ for the ambient packet and $q:B\to C$ for the map on component groups. With any fixed general linear factor incorporated in $I$, the identity reads

$$
\sum_i \chi_i(b) I(\sigma_i) = \sum_j \psi_j(qb)[\pi_j] \qquad (b\in B).
$$

The coefficients of $I(\sigma)$ are complex numbers with finite support on the ambient irreducible classes. The calculation is conditional on this identity. A representation-theoretic application requires identifying these coefficients with the actual multiplicities. No semisimplicity conclusion follows from the formal characters alone.

For finite $B$, Fourier extraction at $\chi_i$ gives `expansion` when the pairing on $L$ is injective. It expresses the induced vector as a sum over the ambient occurrences with restricted character $\chi_i$. In particular `outside` gives zero off the ambient packet. If the ambient labels are distinct, evaluation at $\pi_j$ gives the indicator of character equality, proving the multiplicity formula and `occurs_iff`.

Even without injectivity or surjectivity of the Levi pairing, distinct ambient labels force every restricted character to occur on the Levi side. Indeed, if the restricted character at $j$ were absent, its Fourier coefficient on the left would vanish, whereas on the right its coordinate at $\pi_j$ is one. With an injective Levi pairing this proves `unique_source`. Conversely `of_expansion` recovers the weighted identity from the constituent expansions and realization of the restricted characters by interchanging the two sums. Each ambient term appears exactly once.
