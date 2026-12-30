# Split action factors on corresponding measurable sets

Consider two locally compact second countable Borel topological groups $G$ and $B$ with continuous group isomorphisms $e:G\to P\times H$ and $d:B\to P\times M$, the factors also locally compact and second countable. Suppose $f:B\to G$ becomes $\mathrm{id}_P\times p$ in these coordinates, for a continuous map $p:M\to H$. Use Haar measures $\alpha$ on $P$, $\mu$ on $H$ and $\nu$ on $M$, with $p_*\nu=\mu$.

Let $t,s$ be central tests on the two second factors with equal cutoff integrals. For arbitrary Haar measures $\xi$ on $G$ and $\eta$ on $B$ and a common complex constant $c$, write $a_G$ and $a_B$ for `kpSplitActionScale` computed with these data on the respective groups. For any measurable $W\subseteq G$, `KPTraceSplitBoxStatement` gives measurability of $f^{-1}W$ and
$$
a_B\,\eta_{\mathbb R}(f^{-1}W)=a_G\,\xi_{\mathbb R}(W).
$$
Here the real value of infinite mass is defined to be zero. The finite integral box is the intended application.

## Proof

By Haar uniqueness and `cutScalar_self`, the scale times the real measure of a set equals its real measure in split product coordinates times the cutoff integral and $c^{-1}$. The compatibility of $f$ with the splittings implies continuity and identifies the pushforward of the split product measure on $B$ with the split product measure on $G$. Applying this identity to $W$ and using the equality of cutoff integrals proves the formula.
