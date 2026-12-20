# The normalized constant term of the twisted unit

`UnitParabolicStatement` isolates the test calculation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.1, pp. 300–301. It also gives the specialization of
weighted parabolic descent needed in II.4.7, p. 307.

## Normalization

Let $G$ be the ambient group, $M$ the Levi, $U$ the unipotent radical,
$i$ the Levi embedding and $j$ its counterpart on twisted spaces.
`UnitChart` uses the normalized constant term of
[`ParabolicChart`](../SimultaneousTransfer/ParabolicIntegral.md), following
Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§5.4, p. 125. In the convention of right conjugation it is
$$
 f_Q(y)=\delta_Q(y)^{1/2}\int_{U\times K}
   \omega(k) f(k^{-1}j(y)uk)\,du\,dk.
$$
The expression printed in MW I.3.1, p. 56, conjugates by $uk$ instead.
That would give a divergent integral at $y=1$ for the untwisted Borel of
$\mathrm{GL}_2$ with trivial character and the hyperspecial unit, since
the integrand would be one on all of $U\times K$. The character in the
unit calculation here is trivial on $K$.

Write $K_M=i^{-1}(K)$ and $U_K=U\cap K$. The chart requires that the
chosen twisted Levi origin map into the ambient twisted coset and that
$i(m)u\in K$ imply $i(m)\in K$. The measures $du,dk$ are s-finite Haar
measures. We assume the Iwasawa pushforward of $dm\,du\,dk$ is $dg$,
with $dm(K_M)=dg(K)=1$. The ambient group is second countable.

`ParabolicVolumeStatement` gives
$$
 du(U_K)dk(K)=1,\qquad \delta_Q(y)^{1/2}=1\quad(y\in\widetilde K_M),
$$
and the membership equivalence
$$
 k^{-1}j(y)uk\in\widetilde K
 \quad\Longleftrightarrow\quad y\in\widetilde K_M\ \text{and}\ u\in U_K.
$$
The product volume follows by taking the preimage of $K$ under Iwasawa
multiplication. For $y$ in the Levi coset, $j(y)$ normalizes $K$ and acts
on $U$, preserving $U_K$. Evaluating the modulus identity on $U_K$ then
gives the square root since $du(U_K)$ is positive and finite. For the
membership test one can write $y=m y_0$, move $u$ across $j(y_0)$ and
apply the projection property. Conjugation by $k$ preserves the unit.

## Descent at the unit

For a Hausdorff ambient group and a topological twisted space,
`ParabolicUnitStatement` supplies one Schwartz–Bruhat test equal to
$1_{\widetilde K}$. Every compatible chart gives
$(1_{\widetilde K})_Q=1_{\widetilde K_M}$ by the three conclusions above.

`WeightedDescent.ParabolicRows` assumes the usual parabolic identity on
the indicated generators and arbitrary Schwartz–Bruhat tests. With the
notation for a starting Levi $M$, an ambient row $H$, an intermediate
Levi $L$ and its partners $L'$, this reads
$$
 J_L^H(\gamma^L,f)=\sum_{L'}d_M^H(L,L')J_M^{L'}(\gamma,f_{Q(L')}).
$$
Each partner uses its own compatible chart from the ambient space of the
left side. `UnitDescentStatement` specializes this identity at the unit
and extends by linearity to the span of the generators, giving
`WeightedDescent.Descends`. The general weighted descent identity and
the chart realizations are inputs to this implication.
