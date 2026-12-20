# Normalized reflection from compact evaluations

`MainDiagram.MaximalValuesStatement` is a compact-picture criterion for the
normalized operator in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.7 and Theorem 6.5.1, Step 4 (pp. 116–117). It is a
derived statement about an arbitrary Weyl lift preserving the Levi.

Let $A$ be a series on a compact open subgroup $K$ with $G=PK$. Write its
inducing family as $\pi_s(m)=\exp(s a(m))\pi_0(m)$. Let $R_s$ intertwine
the induction with the induction of $w\pi_s$. On a nonempty open region $U$
assume that $R_s$ is the absolutely convergent Weyl integral for the given
representative and measure times $\mathrm{mult}(s)$. Assume also
`Series.ClearedValues` for $R$, so that one nontrivial entire denominator
clears all its compact point evaluations off the zeros of that denominator.

On any preconnected open set $S$ containing $U$ and zero,
`MaximalReflection.Normalized` with $r(s)=\mathrm{mult}(s)^{-1}$ is then
equivalent to `Series.CompactValue`. This last condition tests flat sections
in the compact chart. Whenever a scalar evaluation of the image at a point
of $K$ has a finite punctured limit at zero, its value there equals that
limit. This condition matters because the denominator may vanish at zero.
The identity on $U$ uses the multiplier directly, including Lean's total
inversion convention. No regularity of the separate normalizing factors at
zero is needed. The criterion concerns continuation and the choice of
value, leaving the existence of limits and invertibility to other arguments.
