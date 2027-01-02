# The character product for a twisted Levi over a local field

`LeviLocalCriterionStatement` specializes the comparison in `WeilCriterion`
to the actual roots and the three local Weil projections. It is a deduction
from the torus correspondence and the two embedding triangles in T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J. Math.
**148** (2026), Theorem 3.4.3 and Lemma 3.4.7, pp. 1244–1246, Proposition
5.4.6, p. 1267, Proposition 5.5.1, p. 1274, Fact 6.1.7, pp. 1279–1280,
Proposition 6.3.1, pp. 1281–1282, and Definition 6.4.1 through Remark
6.4.6, pp. 1283–1285. The criterion in both directions is a consequence
of these formulas. It uses no packet correspondence for a reductive group.

## Local and geometric data

`LeviLocalCriterionAt` uses an absolute projection $\omega$ and an ordinary
normalized family. The statement takes the geometric family over every
characteristic-zero nonarchimedean local field, the real family over
$\mathbb R$ and the complex family over $\mathbb C$, with the projections
and reciprocity conventions in `SignedOrdinary`. For every finite Galois
normed extension $K/F$ there is an embedding into the algebraic closure.
For every such embedding use restriction $q$ of $\omega$, `artin` on the
Weil stabilizers and `ofAbsolute` on the ordinary correspondence, all in
the same coordinates.

Let $M\subset G$ be a twisted Levi, $a:M\to T$ its abelianization and
$j:S\to M$ a maximal torus split by $K$. The data $A,C,D$ come from the
internal, complementary and full roots of $S$. The statement supplies
maximality in $G$, the signed complement, the partition and a datum $Q$
on $T$ indexed by the actual Weyl orbits in $C$, with reduction $\pi$.
In particular, orbits with equal sums retain their separate indices.
The open quotient and continuous lift are
$$
b:\widetilde S_A\times_{S(F)}\widetilde S_C\to\widetilde S_D,
\qquad l:\widetilde S_C\to\widetilde M.
$$
Here $\widetilde M$ is the pullback of $\widetilde T_Q$ along $a$.
The map $b$ is over $S(F)$ with kernel the diagonal signs, while $l$
lies over $j$ and preserves the signs. Continuous χ-data for $Q$ exist.

## Dual hypotheses and conclusion

Use the aligned coordinates of `Triangles`. The inputs are reduced split
pairings for the two maximal tori, compatible bases and the equivariant
quotient of the cocharacter lattice by the internal coroot span. There is
a surjection $f$ from this quotient to the cocharacters of $T$, with torsion
kernel and composite induced by $aj$. Fix pinned matrix realizations over
$q$, an inclusion $i$ of the dual torus in the dual Levi in those coordinates
and a continuous injective dual map $h$ into the ambient group inducing the
specified map on that torus. Use ordinary extensions with the given kernel
and projection maps, exact topology for the ambient extension and a
`DualExtension` $Y$ on the Levi with the prescribed center and splitting.
The internal pinned lift $k$ and the continuous ambient section $n$ must
satisfy the two pinned lift formulas of `Triangles`, with conjugation by
$n$ on the image of $h$ implementing the splitting action. The assertion
uses these realizations as inputs.

For any three Tits systems on $A,D,Q$ there are compatible gauges $p,d,c$,
a relative section law, canonical internal and full embeddings $u_M,v_G$
and covered embeddings $\alpha,\eta$ with $\eta\alpha=v_G$. In the ordinary
coordinates the value of $\alpha$ on $(z,w)$ is $i(z)k(w)s(w)$ with $s$
the ordinary splitting. The Levi twist uses the pullback along $f$ of
the Tits cocycle on $Q$ at $c$.

For any continuous χ-data $\beta$ on $Q$ and Weil choice, let $r_\chi$
be the resulting cochain mapped by the dual of $f$ and then by `Y.center`.
There are a genuine χ-character on $\widetilde T_Q$, its pullback $\theta_M$
to $\widetilde M$, the two genuine torus correspondences and a Weil
isomorphism $\tau$ multiplying on the left by $r_\chi(w)$ over $w$.
The composite with $\eta$ sends $x s(w)$ to $h(x r_\chi(w))n(w)$,
suppressing kernel inclusions.

For each genuine $\delta$ on $\widetilde S_A$ there is a unique genuine
$\theta$ on $\widetilde S_D$ satisfying
$$
\theta(b(x,y))=\delta(x)\,\theta_M(l(y)).
$$
For arbitrary $\delta,\theta$, with representatives $\phi,\psi$ of
their respective parameter classes, this product identity is equivalent
to each of the following conditions. Write $\phi_w,\psi_w$ for their
dual components and $\tau_1,\tau_2$ for the unique parameter twists.

* For a single $z\in\widehat S$ and every $w$,
  $r_\chi(w)i(\phi_w)=i(z\psi_w\,{}^{q(w)}z^{-1})$.
* The maps $\tau u_M\tau_1$ and $\alpha\tau_2$ are conjugate by an
  element $i(z)$ of the covered Levi kernel.
* The maps $\eta\tau u_M\tau_1$ and $v_G\tau_2$ are conjugate by an
  element $h(i(z))$ of the ambient kernel.

In each case the element conjugates the right side to the left. The
specified image of the dual torus is essential to the converse.
