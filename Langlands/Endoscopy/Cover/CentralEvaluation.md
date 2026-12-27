# Central parameters on a cover given by a torus presentation

`CentralEvaluationStatement` isolates the descent used to obtain the
comparing character in Kaletha, *Covers of reductive groups and functoriality*,
arXiv:2209.14357v2, §4.5, pp. 65–67. It combines the evaluation of Weil
cochains with the splitting and quotient of Constructions 2.3.1 and 2.3.3
(pp. 21–22). The statement concerns the full cover before a pushout to a
finite kernel.

Let $N\xrightarrow{f}M\xrightarrow{c}Z$ be equivariant maps of additive
groups with $cf=0$. The two torus inputs provide ordinary correspondences
and bounded cochain lifting for $M,N$. Assume naturality along $d:U\to T$
and a splitting $\sigma$ over $U$ satisfying the corrected cocycle formula
and projecting to the map of the torus presentation $P$. The presentation
has a central exact sequence $U\to H\to G$ and a split projection $H\to T$.

Given a two-cocycle $t$ for $Z$ and a continuous parameter cochain $u_0$
above it, set $a=(c^*t,1)$, the central hypercocycle. There is a unique
continuous character $\chi$ of the full torus cover which evaluates a
kernel element $k$ at $a$ and whose pullback to the universal torus cover
has Weil value given by $c^*u_0$ above $c^*t$ in the sense of `HasWeilValue`.

This character is trivial on $\sigma(U)$. It gives a unique continuous
character $\mu$ of the group cover whose value on the class of $(y,h)$
in the pullback is $\chi(y)$. On the kernel $\mu$ still evaluates at $a$,
on the lift of $\ker(H\to T)$ it is trivial, and on the chosen torus lift
it recovers $\chi$.
