# The compact Levi factor in the unipotent measure formula

In Arthur, *The local behaviour of weighted orbital integrals*, §5,
pp. 245–247, the unipotent measure includes an average over a compact
subgroup of the Levi. In §6, pp. 250–253, the integration also involves
the radical and a compact subgroup of the ambient group.
`RaoQuotientStatement` isolates a measure consequence used for the
shift calculation in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–195. The statement assumes
the measure formula on the Levi quotient. The file does not prove the
consequence or the formula.

Use `ParabolicMeasures` for second countable locally compact Hausdorff
groups $M,G$, their twisted spaces and closed subgroups $A,H$. Write
$i:M\to G$ for the Levi embedding, $U$ for the radical and $K$ for the
ambient compact subgroup. Use the Haar measures $du,dk$ specified in
the Iwasawa identity. Let $d\bar m$ on $A\backslash M$ and $d\bar g$
on $H\backslash G$ be the corresponding quotient measures with
compatible stabilizer measures.

## Inputs

`LeviAverage` uses a compact subgroup $L$ of $M$ with $i(L)\subseteq K$
normalizing $U$, and a finite measure $dl$ on $L$. Let $dy$ be a
finite measure on $J$ and let $d\nu,dn$ be sigma finite measures on
$E,N$. The following maps preserve the indicated measures, including
measurability.

| Map | Source | Target |
| --- | --- | --- |
| $y\mapsto (l(y),k(y))$ | $dy$ | $dl\times dk$ |
| $(x,l)\mapsto A r(x)l$ | $d\nu\times dl$ | $d\bar m$ |
| $n\mapsto s(n)$ | $dn$ | $du$ |

For example $d\nu$ can include the square root density on the
unipotent parameter. Only the displayed quotient map needs to be
measurable in the second row. The choice of representatives $r$ need
not itself be measurable.

## Conclusion

Set $a=i(l(y))$. For the product measure $dy\times(d\nu\times dn)$
the map `source` sends
$$ (y,x,n)\longmapsto
  (A r(x)l(y),\ a^{-1}s(n)a,\ a^{-1}k(y)) $$
to the full parabolic product measure $d\bar m\times(du\times dk)$.
Indeed the compact group $i(L)$ acts by Haar preserving automorphisms
on $U$. One can saturate a compact neighborhood of the identity under
this group to obtain an invariant compact set of finite positive Haar
measure, then use uniqueness of Haar measure. For fixed $l$ the last
coordinate change preserves $dk$ by left invariance. Product integration
and the three assumptions now give the asserted measure.

Projection to the first two coordinates gives `marginal`, with target
$dk(K)\,(d\bar m\times du)$. Composing instead with the Iwasawa
quotient map gives pointwise
$$ H i(r(x)l(y))\,a^{-1}s(n)a\,a^{-1}k(y)
   = H i(r(x))s(n)k(y). $$
Thus `quotient` has target $d\bar g$ by `ParabolicChart.quotientMeasure`.
The inverse conjugation in the second coordinate is essential for
using the same variables in these two conclusions.
