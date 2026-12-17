# The connected centralizer after a central translation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.4.8, p. 309, use equisingularity after moving the support in general position
near the identity of the split center. `ShiftCentralizerStatement` isolates the
algebraic argument for one class. It allows any characteristic-zero field $K$
containing the characteristic-zero nonarchimedean local field $F$. For the
geometric interpretation take $K=\overline F$.

## The subgroup condition

Use a finite type affine group scheme $G$ over $K$ and a closed subgroup
functor $M$ representing the Levi. For a semisimple twisted representative
$\eta$ use its automorphism $y=\operatorname{Ad}(\eta)$ of $G$. The fixed
subgroup of $y$ is the centralizer of $\eta$. `Equisingular M y` says that its
neutral component maps into $M$, on all test schemes. This is the containment
criterion in II.1.2(1), p. 185. In II.2.6, pp. 267–268, one applies it to the
geometric class corresponding to the semisimple part on the endoscopic side.
The class can be used even if it has no rational representative in the twisted
Levi.

`exists_smooth_fixed` proves that a representative of the fixed subgroup exists
with the smoothness and affineness quantified over in this definition. The fixed
subgroup is closed and Cartier's theorem applies in characteristic zero.
`equisingular_of_fixed` proves that it suffices to put every vector fixed by
$d y$ in $\operatorname{Lie}(M)$. Indeed, for a smooth connected affine group
mapping to the fixed subgroup, the image of each tangent vector is fixed, as
seen on dual numbers. The inverse image of $M$ is closed, smooth by Cartier,
and has full tangent space. The smooth closed subgroup criterion makes this
inverse image the whole connected group. Apply this to the neutral component
of any smooth affine representative.

## Translation data and conclusion

Write $a\in(F^\times)^I$ for a point of a split torus, $z(a)$ for its action
on $G$, $c\in C$ for a class and $y(c)$ for the action of its representative.
Supply the following data.

* `ShiftWeights` uses finitely many integral characters $S$ and linear maps
  $P_\alpha$ on $\operatorname{Lie}(G)$. Their joint kernel lies in
  $\operatorname{Lie}(M)$. They commute with each $d y(c)$ and satisfy
  $P_\alpha d z(a)=\alpha(a)P_\alpha$, with scalars mapped into $K$.
  Projections onto the nonzero central weight spaces give the intended model.
* `ShiftRepresentatives` compares the chosen representative for the shifted
  class $\sigma(a,c)$ with the translated representative near one, for each
  $c$. A linear change of coordinates preserving $\operatorname{Lie}(M)$ in
  both directions intertwines $d y(\sigma(a,c))$ with $d z(a)d y(c)$. This
  permits changes of representative by Levi conjugacy. The map $\sigma$
  includes any torus map used to shift on the endoscopic side.

The statement asks for each $c$ that, sufficiently near one, every $a$ with
$\alpha(a)\ne1$ for all $\alpha\in S$ makes $y(\sigma(a,c))$ equisingular.
The neighborhood may depend on $c$. The expected obstruction on a weight space
is that $\alpha(a)^{-1}$ is an eigenvalue of $d y(c)$. Only finitely many
scalars occur. The statement takes the weight and representative comparisons
as hypotheses and makes no density assertion for the general-position set.
