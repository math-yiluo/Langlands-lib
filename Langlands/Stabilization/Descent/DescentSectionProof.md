# From torus lifts to the split endoscopic extension

`descentSection` proves `DescentSectionStatement` in the matrix model of the
L-group. The construction follows Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.6.4, pp. 837, 839 and 841–842.
The normalizer section $r$ includes the Weil action, so $w_S(s)=r(w)s r(w)^{-1}$.
For the given torus lifts $s,t$ put $S=s\widehat\theta$ and write

$$
c(w)=t(w)^{-1}r(w),\qquad
b(w)=t(w)\widehat\theta(t(w))^{-1}s\,w_S(s)^{-1}.
$$

Here $\widehat\theta(x)$ denotes conjugation by the twist matrix. The formula
for $b$ solves (2) on p. 841 for the central representative. Its centrality is
a hypothesis.

## The section and the intertwining identity

The crossed law writes $t(wv)$ as $t(w)$ times $r(w)t(v)r(w)^{-1}$.
Both factors lie in the abelian subgroup $T$. Commuting them before inversion
and using multiplicativity of $r$ gives $c(wv)=c(w)c(v)$. The pair $(c(w),w)$
lies in the L-group since it equals $(t(w),1)^{-1}(r(w),w)$.

To prove $S c(w)=b(w)c(w)S$, multiply on the left by $t(w)$. The resulting
left side is

$$
t(w)s\widehat\theta(t(w))^{-1}\widehat\theta r(w)
= b(w) r(w) S.
$$

Indeed $s$ commutes with $\widehat\theta(t(w))^{-1}$ in $T$, the twist
commutes with $r(w)$, and $w_S(s)^{-1}r(w)s=r(w)$. The right side after
multiplication also equals $b(w)r(w)S$ since $b(w)$ commutes with $t(w)$.
Cancellation proves the matrix form of (3).

## The cocycle and the global datum

For any $(x,w)$ in the L-group, $c(w)^{-1}x$ belongs to the dual group and
commutes with $b(v)$. Hence $x b(v)x^{-1}=c(w)b(v)c(w)^{-1}$. Apply the
intertwining identity first to $wv$ and then separately to $w$ and $v$ to get

$$
b(wv)c(wv)S=S c(w)c(v)=b(w)c(w)b(v)c(v)S.
$$

Right cancellation of $c(wv)S$ gives $b(wv)=b(w)x b(v)x^{-1}$ for every
such $x$, as required by `IsCocycle`. Both $b$ and $c$ are continuous by
their product formulas.

With $S$ semisimple and the dual group closed, `MatrixSection.datum` gives
the datum for $b$ using the section $c$ and the trivial coboundary from $b$
to itself. The prescribed cocycle $a$ enters `GlobalEndoscopicDatum` through
the given local cohomologies between $a$ and $b$, allowing the kernel of
localization in $p_2$. Finally `MatrixSection.mem_extension` and
`MatrixSection.kernel` identify every fibre with the right translate of
the connected centralizer $\widehat G'$ of $S$ in the dual group,

$$
(x,w)\in\mathcal G'\quad\Longleftrightarrow\quad x c(w)^{-1}\in\widehat G'.
$$
