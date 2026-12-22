# The Shapiro cocycle in induced coordinates

Kaletha, *Global rigid inner forms*, §3.5 and Appendix B, pp. 76–77,
Lemmas B.3–B.4, uses a section to transfer continuous cocycles. Let
$\delta:D\to G$ have normalized equivariant retraction $r$. For a
normalized two-cocycle $c$ with values in a commutative group $A$ with
$D$-action, put
$$
Z(a,b,d)=a\cdot c(a^{-1}b,b^{-1}d).
$$
`ShapiroSection.two` gives the value at $t\in G$ of the induced factor set
$$
S_r(c)(\sigma,\tau)(t)=Z(r(t),r(t\sigma),r(t\sigma\tau)).
$$
Left equivariance of each function of $t$ follows from that of $r$ and
$Z$. The action of $G$ is right translation of $t$. The homogeneous
cocycle identity gives `two_cocycle` for this action. Restriction along
$\delta$ and evaluation at $1$ recover $c$. `two_congr` transports a
coboundary via the analogous map `oneCochain`. The continuity lemmas
prove joint continuity in the group arguments and the evaluation coordinate
when the original cochains and action are continuous.

For a second retraction $u$, put $a=r(t)$, $b=r(t\sigma)$, $x=u(t)$,
$y=u(t\sigma)$. `change` is $B(\sigma)(t)=Z(a,b,x)/Z(b,x,y)$.
The first factor in the display in Lemma B.4 is read with a comma
between its first two entries, since the homogeneous cocycle takes
three arguments. `change_spec` verifies the resulting identity
$S_r(c)/S_u(c)=\partial B$. More precisely, write
$d=r(t\sigma\tau)$ and $z=u(t\sigma\tau)$. After clearing denominators,
the proof applies the homogeneous cocycle identity successively at
$(a,b,d,x)$, $(b,d,x,y)$ and $(d,x,y,z)$. The comparison is continuous
and left equivariant in the same sense as the degree-one construction.
