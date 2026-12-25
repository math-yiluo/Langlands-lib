# Moving Levi orbits in radical coordinates: the proof

`Langlands.Endoscopy.Weighted.Unramified.radicalFiberStatement` proves
[`RadicalFiberStatement`](RadicalFiber.md). This statement is the passage to
product coordinates before the unipotent substitution of Arthur, *The local
behaviour of weighted orbital integrals*, §6, pp. 250–252, used for
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–196. The proof is measure theory: it uses the chart data of
each `Piece` as given and constructs nothing.

Write
$$
J(b)=\delta(b)\int_{H\backslash M}\Psi_b\,d\nu,\qquad
\Psi_b(Hg)=f(g^{-1}p_bg)\,\omega(g)\,v_b(g),
$$
for `MovingOrbit.integral` and `MovingOrbit.integrand`. The function
$\Psi_b$ is `twistedIntegrand`, the descent of $g\mapsto f(g^{-1}p_bg)\,
\omega(g)\,v_b(g)$ to $H\backslash M$. Thus its value at the coset of $g$ is
the displayed product by definition.

## Iterated integrals along a measure preserving map

`integral_eq_iterated_of_measurePreserving` is a lemma of general measure
theory. Let $dy$, $dx$, $dn$ be s-finite measures and let
$\varphi : Y\times X\times U\to Q$ carry $dy\times(dx\times dn)$ to
$\sigma$ (`MeasurePreserving`). For $F$ integrable for $\sigma$,
$$
\int_Q F\,d\sigma=\int_Y\int_X\int_U F(\varphi(y,x,n))\,dn\,dx\,dy .
$$
Since $\sigma$ is the image measure, `integral_map` rewrites the left side
as the integral of $F\circ\varphi$ over the product. The function
$F\circ\varphi$ is integrable on the product, and `integral_prod` applies
twice. It is used once for $Y\times(X\times U)$. For almost every $y$ the
section is integrable on $X\times U$ (`Integrable.prod_right_ae`), and it
is used again there.

## One piece

`MovingOrbit.exists_correctedTerm_of_piece` takes one piece $\sigma$ with
its chart data: $R$, $C$, the Levi data $A$, the extremal data $V$ and $w$,
the maps $j$, $r$, $k$ and the scalar $c$. It returns the corrected term
$$
g_\sigma=C.\mathrm{orbital}(v'),\qquad v'(b,x,n)=v_b(r(x)\,j(n)),
$$
together with the scalar $c$. The term belongs to `correctedTerms`, with the
same chart data as witnesses. The hypotheses of `Piece` contain all the
conditions of `correctedTerms`. These are nonemptiness of `C.L.K`,
`IsRootSet`, `IsLeviSpace`, `Realizes`, `Denominators`, `Bounds`, and
`A.Corrects` for the weight $v'$.

The lemma asserts that, eventually at $b$ near one in general position,
integrability of $\Psi_b$ for $\sigma$ implies
$\delta(b)\int\Psi_b\,d\sigma=c\,g_\sigma(b)$. Take $b$ in the generic
germ of the last condition of `Piece`. There $\delta(b)=c\,R.\mathrm{factor}(b)$.
The lemma above applies to the map
$(y,x,n)\mapsto H\,r(x)j(n)k(y)$ and gives
$$
\int\Psi_b\,d\sigma=\int\!\!\int\!\!\int\Psi_b\bigl(H\,r(x)j(n)k(y)\bigr)\,dn\,dx\,dy .
$$
Unfolding `OrbitChart.orbital` and `RadicalOrbit.term`, we have
$c\,g_\sigma(b)=c\,R.\mathrm{factor}(b)\int\!\int\!\int
C.\mathrm{pull}(b,y,x,n)\,v'(b,x,n)\,dn\,dx\,dy$. Here `C.pull` is the chart
test at $n^{-1}(a(b)\xi(x))n$. The two iterated integrals agree by
`integral_congr_ae`, applied once in each variable, outside in. This uses
the nested almost everywhere conditions of `Piece` in the same order, so
the comparison needs no joint measurability. At a point where the
conditions hold, put $g=r(x)j(n)k(y)$. The first condition says that
$f(g^{-1}p_bg)\,\omega(g)$ equals $C.\mathrm{pull}(b,y,x,n)$, so
$\Psi_b(Hg)=C.\mathrm{pull}(b,y,x,n)\,v_b(g)$. If the pulled back test
vanishes, both integrands vanish. Otherwise the second condition gives
$v_b(g)=v_b(r(x)j(n))=v'(b,x,n)$.

## The finite sum

In `radicalFiberStatement`, the cover writes $\nu=\sum_{i<N}\sigma_i$, and
`choose` selects for each piece the term $g_i$ and scalar $c_i$ of the
lemma. The candidate is $\sum_i c_i\,g_i$. It lies in the complex span of
`correctedTerms` by `Submodule.sum_mem` and `Submodule.smul_mem`. The
index set is finite, so `Filter.eventually_all` gives a common generic
neighbourhood for all pieces. Intersect it with the neighbourhood where
$\Psi_b$ is integrable for $\nu$. There `integrable_finsetSum_measure`
gives integrability for each $\sigma_i$, and `integral_finsetSum_measure`
gives
$$
J(b)=\sum_i\delta(b)\int\Psi_b\,d\sigma_i=\sum_i c_i\,g_i(b).
$$
Finally, `GenericEq` asks for equality near one off the root walls. This
is the eventual equality within `positions F S` above, by
`eventually_nhdsWithin_iff`.
