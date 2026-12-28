# Classical products at unramified twists

`PadicTwistedProductStatement` is a pointwise reduction of Proposition 1.7.2 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3. It uses the lift correction and the two same-Levi identities of §A.6. The base Weil–Deligne pairs are held fixed as the block parameter varies.

Let $L,M,N$ be the three classical Levi data, with $L,M$ standard and satisfying `ClassicalFold.Form`. Take signed permutations $a,b$ with $a$ relative from $L$ to $M$, weight and root paths realizing the two steps, and lifts $r,s,t$ with the prescribed Tits correction in a frame realizing $L$ on $D$. Use `PadicClassical.Parameter` at $L$ for the splitting, the continuous pairs $A_\beta$, their duality on returning weights, the pinned action and the torus character. Assume that $\pi$ acts on $y(-1)$ by the given character for all cocharacters $y$ of the split center.

At $z\in\mathbb C^\iota$ use the twist $\sigma=\pi_z$ defined by the given valuation homomorphism and real base. Write $\kappa_a(z),\kappa_b(z),\kappa_{ba}(z)$ for the three `arrowAt` factors. The first and direct arrows use the given lattice elements $w_i$ and pairs $A_\beta$. The middle arrow uses $aw_i$ and $A_{a^{-1}\beta}$. Each factor multiplies the inverse lambda product over the inverted reduced labels by the epsilon product over the inverted dual weights. The epsilon argument for a source weight $\beta$ is

$$\tfrac12+\sum_i z_i\,\beta(w_i).$$

For same-Levi families $B$ at $\sigma$ and $B'$ at $r\sigma$, assume multiplicativity of $B$ on the triple $D,r^*D',t^*D''$ and compatibility with left translation by $r$ on the second step. Denote left translation composed with the corresponding same-Levi entry by $T$, including the indicated scalar multiplier. Then

$$T_t(\sigma,B,\kappa_{ba}(z))=
 I_{D''}(\mathrm{cast})\circ T_s(r\sigma,B',\kappa_b(z))
 \circ T_r(\sigma,B,\kappa_a(z)).$$

Here `cast` is the identity on the inducing space identifying $s(r\sigma)$ with $t\sigma$. The reduction exploits the dual epsilon product at complementary arguments for returning weights and triviality of the unramified character on $y(-1)$. It allows arbitrary block characters and valuation data. In an application the block shifts must describe the parameter of the twist, and the two same-Levi identities must be supplied for the normalized families. This statement does not assert their regularity or existence.
