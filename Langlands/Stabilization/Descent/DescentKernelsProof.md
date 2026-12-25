# Proof of the kernel comparison

`descentKernels` proves `DescentKernelsStatement`, the identity of inverse
kernel orders in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VI.6.10 (12)–(13), printed pp. 725–726.

All orders are `Nat.card` and all indices are `Subgroup.relIndex`, both zero
for an infinite cardinal. The multiplicativity lemmas used below
(`Subgroup.relIndex_ker`, `Subgroup.relIndex_mul_card`,
`Subgroup.relIndex_mul_relIndex`) hold with this convention, so the proof
needs no finiteness hypothesis.

If $f$ is surjective then $f$ maps the kernel of $gf$ onto the kernel of
$g$. By `Subgroup.relIndex_ker`, the index of $\ker f$ in $\ker(gf)$ is
$|\ker g|$. Multiplication by $|\ker f|$ gives the order of the composite
kernel. When $f$ is the quotient projection by $N$, this also computes
$|\ker g|$ as the index of $N$ in the preimage of $\ker g$.

Apply the quotient case to each `branch`. A representative in $M_v$ maps
to one in both quotients precisely when it belongs to $R_v\cap L_v$.
Since $R_v\le M_v$, the index in this intersection is the same whether
computed inside $M_v$ or inside $H_v$. This proves (13). The source deduces
(13) from an exact diagram comparing $\widehat\iota_v$ with a second map
$\widehat\kappa_v$; the Lean proof reads the kernel of $\widehat\iota_v$
directly. In the same way the preimage for `diagonal` is the intersection
`common`, and that for `vertical` is $G'\cap M$ inside $M$.

The ambient embedding and Levi isomorphism preserve relative indices.
Thus the barred orders of $D,E$ are $[G':G]$ and $[H:M]$. Surjectivity
of `vertical` gives $M G'=H$ by lifting every coset of $G'$ to $M$.
Consequently $[G':G'\cap M]=[H:M]$. Multiplying indices along
$G\le G'\cap M\le G'$ gives $|\ker(\mathrm{vertical})|\,[H:M]=[G':G]$.
In the elliptic case `iLevi D E` is the quotient of the barred order of
$E$ by that of $D$, and cancelling the nonzero barred order of $E$ shows
that it is the inverse order of the vertical kernel.

Finally the kernels of a product map and a family of maps are products
of the component kernels. The two paths of the diagram on p. 725 are equal
by the hypothesis `Commutes`. Count the common kernel of the two paths using
multiplicativity for composites, which applies because $d$, `vertical`
and `diagonal` ∘ `vertical` are surjective, and these product formulas. Cast to
the rationals and invert. Substituting the three index calculations gives
(12).
