# Separating the two assignments of the sign blocks

Let $u,v$ be signs on the $m+1$ planes of the weight and coordinate charts respectively. With $s.\mathrm{NO}=2(m+1)$, chamber $C$ of weights $k_j$ and move $a$, `Chamber.signFibre` is

$$
 F_{u,v}(t)=\sum_{\substack{b\in\mathrm{ParityMoves}(a)\\ b_*u=v}}
 \mathrm{sgn}(b.1)\prod_j (b\cdot t)_j^{k_j}.
$$

Here `pushSigns` transports by the inverse of the plane permutation. The equality $b_*u=v$ holds exactly when $b^*v=u$, so the two lists have the same number of positive signs. `signFibre_zero` uses this to show vanishing if the sizes disagree.

Write $[v]$ for the image of $v$ in `RotationDual`, and $\langle z,v\rangle$ for `signLabel m z v`, with $z$ the reference signs. The [quotient coefficient](ProductRealRotationDual.md) satisfies `Chamber.dualAlternant_representatives`,

$$
 B_{[u],[v]}(t)=
 \frac{\langle z,v\rangle}{\langle z,u\rangle}F_{u,v}(t)
 +\frac{\langle z,-v\rangle}{\langle z,u\rangle}F_{u,-v}(t).
$$

Indeed, equality in the quotient means the ratio is diagonal, hence one sign list equals the other or its negative (`toRotationDual_eq_iff`). The two representatives are distinct by evaluation at the distinguished plane. On each of these two sets of moves the ratio in `rotationLabel_placementSigns` is constant by reindexing the pairing. The two cases are thus disjoint and their sums give the displayed expression. If $u,v$ have the same number $d$ of positive signs and $2d\ne m+1$, `dualAlternant_unbalanced` drops the second term since the positive counts of $v$ and $-v$ add to $m+1$. When $2d=m+1$ this count alone excludes neither term.

For a marking $r$ of the same signature as $z$, `Chamber.markedAlternant_representatives` gives the direct expression for the [marked alternant](ProductRealRotationAlternant.md) with spectral weight $y\mapsto\lambda_y([u])$,

$$
 \sum_{v\in\mathrm{PairSigns}(m)}
 \frac{\langle r,v\rangle}{\langle z,u\rangle}F_{u,v}(t).
$$

This follows by inserting the indicator of $b_*u=v$ and summing over $v$ first. Reindexing the numerator gives $\langle b^*r,u\rangle$ and division by the reference pairing gives the required relative label. The calculation concerns finite sums and does not require the representation theoretic hypotheses for applying the character formula.
