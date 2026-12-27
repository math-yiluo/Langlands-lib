# Projecting auxiliary heights modulo the centre

In Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.2.2, p. 958, the remark following the central
output integral uses the projection of auxiliary heights to pull back
cutoffs. In VIII.3.6, pp. 965–966, the elliptic argument following (1)
uses a cutoff at one height and the rapid decrease of the resulting
stable coefficients. The lattice calculation here allows quotient
heights as in Arthur, *A stable trace formula III*, §4, proof of
Lemma 4.3, pp. 56–57.

Let $\Gamma$ be a discrete subgroup of a finite-dimensional real normed
space $E$ and $P\leq\Gamma$ a subgroup of periods. `AuxiliaryHeight`
uses a continuous linear map $F:E\to V$ killing $P$, where $V$ is a real
normed space. Assume each $b\in\Gamma$ with $F(b)=0$ has a positive
multiple in $P$. No choice of a common lattice of heights is required.

* `height` is the induced map $h:\Gamma/P\to V$. Its kernel is a
  subgroup of a finitely generated abelian group and hence finitely
  generated. The multiple condition makes it torsion, so it is finite.
  Each nonempty fibre is a translate of the kernel. `fibre` lists the
  classes above a height, including the empty list off the image.
* `height_bound` chooses a representative of $q$ of norm less than
  $1+\|q\|$ for the quotient seminorm. This gives
  $1+\|h(q)\|\le (1+\|F\|)(1+\|q\|)$.
* For $a$ in `rapidSequences` on $\Gamma/P$, `rapid_sum` places
  $x\mapsto\sum_{h(q)=x} a(q)$ in `rapidSequences` on any subgroup
  $\Lambda$ of $V$. For each natural number $k$ the norm weighted by
  $(1+\|x\|)^k$ is bounded by
  $$(1+\|F\|)^k\sum_{q\in\Gamma/P}|a(q)|(1+\|q\|)^k.$$
  The sum is finite by `quotient_moments`. For finite-dimensional $V$,
  `decreasing_sum` converts the result to `RapidlyDecreasing` by
  `rapid_iff_linear`. The fibre sums use counting measure.
