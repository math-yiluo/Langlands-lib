# Paired extensions in two component conventions

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin use a twisted endoscopic
character identity to normalize the extension on the inducing
representation in §1.10 of *Local intertwining relations and co-tempered
A-packets*. `LeviIndexStatement` is a change of coordinates for the
product version of this identity. It uses the component conventions of
`Classification.LocalIndex` and the shifted extension of
`Classification.LeviSignedTrace`.

Fix a presentation with residual group $G_0$, a Weyl element $w$, a
residual component label $s$ and $\epsilon\in G_0$. Write $A_c$ for the
given extension on the inducing representation $\pi_c$ and $\alpha$ for
the automorphism of the Levi from the lift of $w$. `pointTrace` uses
$A_c$ with the original Haar measures, Arthur weights and packet
occurrences. Its denominator is the subgroup index of the identity
component in $G_0$. `LeviProduct.pairedTrace` uses
$\pi_c(1,\epsilon)A_c$ with the table index. Write $d(G)$ for
`B.correction`, equal to two at the split even zero-dimensional endpoint
and one elsewhere. Under `B.TrivialEndpoint`, the table index is
$d(G)$ times the subgroup index.

Let $L$ be left translation of the source test by
$\alpha^{-1}(1,\epsilon)$. The first conclusion identifies the original
trace at $L\phi$ with $d(G_0)$ times the shifted trace at $\phi$.
For an auxiliary group $H$ with distribution $S$, let $P$ and $Q$ be its
tensor products with the two stable packet sums for the prescribed split
of the residual parameter. `pointTarget` uses the two subgroup indices
and `rowTarget` the two table indices. Tests $k$ on the triple product
are supported on the identity components in both residual factors
$G_+$ and $G_-$.

For any matching relation $M$, the identity of the original trace with
$P$ on matches is equivalent to that of the shifted trace with $Q$ for
the relation

$$
N(\phi,k)=M\left(L\phi,\frac{d(G_0)}{d(G_+)d(G_-)}\,k\right).
$$

In particular the original identity gives the normalization in
`LeviCycles.Formula` on a target $g\otimes\sum_j k_j^+\otimes k_j^-$
matched by $N$. Its value is $S(g)$ times the sum of the two-factor
endoscopic values, including the empty sum. The theorem neither assumes
that the lift fixes the residual multiplier nor constructs a normalized
extension. The matching identity itself is the hypothesis of this last
implication.
