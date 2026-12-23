# A simultaneous lift for Tate's two idèle components

`Index.TatePair.assemble` constructs a cocycle in the middle component
of Tate's diagram in Kaletha, *Global rigid inner forms* (2018), §3.1,
with full idèles in the top row. This is the cochain calculation for
representatives satisfying an exact compatibility condition.

A `TatePair` consists of a normalized global idèle class cocycle $c$
and a normalized idèle cocycle $l_v$ on each decomposition group $D_v$
for $v\in S$. Projection $p:J(E)\to C(E)$ must carry $l_v$ to the
restriction of $c$ as functions. The global cocycle is transported to
the finite quotient $Q$ by the fixed-field equivalence. No particular
fundamental classes are prescribed by this construction.

On each orbit $Q/D_v$ choose the normalized section `tateSection`.
Let $L$ denote `TateSection.two` applied to $l_v$. Lift the comparison
cochain `TateSection.adjust` for $c$ to a function $b$ with values in
idèles using `ideleRep`, which sends $1$ to $1$. Define

$$
T(q,r)_w=\frac{b(q,w)\,q(b(r,q^{-1}w))\,L(q,r)_w}{b(qr,w)}.
$$

The formula `adjust_spec` and $p(l_v)=c|_{D_v}$ give
$p(T(q,r)_w)=c(q,r)$ at every place. Consequently each value of $T$
belongs to `TateValue`. To check the cocycle equation, `entry_cocycle`
clears denominators, applies `shapiro_cocycle` and rearranges the
remaining commuting factors. Normalization follows from that of $L$
and $b$.

`assemble_global` recovers $c$ by the projection formula for the entries.
At the identity coset the correction is trivial on $D_v$. The restriction
formula for `TateSection.two` then gives `assemble_local`, which recovers
$l_v$ itself. The resulting cocycle can be used directly in
`TateCocycle.finiteClass` at an admissible level.
