# Extending a function from the regular norm-one torus

The regular formula for elliptic transfer in Kaletha, *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, pp. 58–59, (2.5.1), determines a
continuous torus function uniquely. The following elementary facts use the
[matrix topology](CentralizerTopology.md) on the norm-one torus $T$ of a
quadratic field $F(\eta)$, where $d=\eta^2$ is nonsquare and $F$ is a
nontrivially normed field of characteristic zero.

The curve `cayley` is
$$
 c(s)=\frac{1+ds^2}{1-ds^2}+\frac{2s}{1-ds^2}\eta.
$$
Anisotropy of the norm on $(1,s)$ ensures the denominator is nonzero.
Direct calculation gives norm one, and continuity follows entry by entry.
The curve passes through one at $s=0$. For $z$ with zero $\eta$-coefficient,
$z c(s)$ has nonzero $\eta$-coefficient for $s\ne0$ and tends to $z$.
This proves `dense_regular`, hence uniqueness by continuity in
`eq_of_eqOn_regular`.

Suppose additionally that $F$ is proper. In `existsUnique_torus_extension`
a complex function on $T$ has a unique Schwartz–Bruhat extension of its
restriction to regular points if around each point it is constant on nearby
regular points. Choose such a constant for each point. For every sufficiently
near point the two constants agree, by choosing a regular point in the
intersection of the two neighborhoods. The resulting function is locally
constant, and compact support follows from compactness of $T$.
