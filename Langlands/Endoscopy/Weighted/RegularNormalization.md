# Normalization of the transferred regular weighted sum

`Langlands.Endoscopy.Weighted.Unramified.RegularNormalizationStatement`
combines the following three assertions. The purpose is to apply a
strongly regular formula written with an ambient component index to a
transfer map written with a Levi component index.

* `MovingDeterminantStatement` considers an integral matrix $\theta$ on
  a lattice of rank $n$ with $\theta^m=1$ for $m>0$ prime to the residue
  characteristic of a characteristic zero nonarchimedean local field $F$.
  If $\det(1-\theta)\ne0$, then $d=|\det(1-\theta)|_F=1$. The intended
  lattice is on the moving quotient for the pinned action. The elementary
  reason is that $1+\cdots+\theta^{m-1}$ vanishes by multiplication by
  $1-\theta$ and cancellation. Thus $mI=\sum_{i=0}^{m-1}(1-\theta^i)$
  factors through $1-\theta$ integrally, so its determinant is a multiple
  of $\det(1-\theta)$.
* `ComponentIndexStatement` takes a twisted point $x$, its full
  centralizer $Z(x)$, a split subgroup $S\le Z(x)$ and a subgroup $M$
  containing $Z_G(S)$. If $Z(x)$ is abelian, then it lies in $M$, by
  commutation with $S$. This identifies the relative indices of a common
  subgroup in $M\cap Z(x)$ and $Z(x)$.
* `RegularRowStatement` assumes the same matrix hypotheses and a transfer
  on the orbital quotients satisfying `Matching.IsTransfer`. At one
  regular index $j$, let $r$ run through a finite family with points
  $\delta_r$ satisfying the preceding centralizer conditions. The
  `leviRow` hypothesis specifies the matching coefficients as a sum of
  point masses at ordinary orbital indices $i_r$ with weights
  $\sqrt d\,\Delta_r/[M\cap Z(\delta_r):C_r]$. Assume the ordinary
  weighted form at the unit test has value $J_r$ on evaluation at
  $i_r$. Then `Ordinary.transferred` on evaluation at $j$ equals
  $$\sum_r \frac{\Delta_r J_r}{[Z(\delta_r):C_r]}.$$
  This uses the transpose of the row identity and linearity, including
  for repeated indices and the empty sum. Both indices are Lean's
  `Subgroup.relIndex` and the equality makes sense even when they are
  zero. For the geometric application $C_r$ is the connected centralizer
  on rational points, of finite index, and $J_r$ already includes the
  discriminant factor and connected quotient measure.

The coefficient and determinant conventions come from C. Mœglin and
J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), I.2.4 pp. 34–35 and II.4.4–5 pp. 303–305
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The ambient sum is in the conventions of J.-L. Waldspurger, *À propos
du lemme fondamental pondéré tordu* (2009), §§2.4, 2.7–8, 3.3–5,
pp. 124, 126–128, 137–139 (`waldspurger-2009-twisted-weighted-fl`,
SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
The three assertions are derived algebraic comparisons. Establishing the
row, the moving action, the subgroup conditions and the identification
of the normalized orbital integrals for particular data remains separate.
