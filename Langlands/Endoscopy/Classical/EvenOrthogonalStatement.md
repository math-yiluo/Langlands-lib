# Component, descent and duality statements for even orthogonal groups

These are proposition definitions in `Langlands.Endoscopy.EvenOrthogonal`.
They use the rational coordinates of [EvenOrthogonal](EvenOrthogonal.md).
This module states the results and supplies no proofs of the targets.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, PDF
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The component identification is in §1.2, pp. 16–17, and the standard
matrices and descent are in §A.3, pp. 140–141. The sign distinguishes the
branch of Theorem 1.8.1(1), p. 27. The statements here concern the
underlying groups and their matrices only. They apply over any field $F$
of characteristic zero, with $m\ge 0$, $n=m+1$, and $d\in F^\times$.

## The group and its flag

* `GeometryStatement` asks for nondegeneracy and
  $(-1)^{m+1}\det(\mathrm{gram})=4d$. Each hyperbolic plane contributes
  $-1$ and the binary block contributes $-4d$. Its isotropic lines exist
  exactly when $d$ is square. The target uses `EpsilonHermitianForm.wittIndex`
  and requires index $m+1$ in that case and $m$ otherwise.
* `ComponentStatement` asks for $\det\epsilon=-1$, $\epsilon^2=1$,
  agreement of matrix and linear determinants, and the exact fibres
  $\mathrm{SO}$ and $\mathrm{SO}\epsilon$ of $1$ and $-1$. It requires
  bijectivity of the defined homomorphism `assemble` and identifies the
  nonidentity action with $g\mapsto\epsilon g\epsilon^{-1}$. Thus from
  `h : ComponentStatement.{0}` the term
  `MulEquiv.ofBijective (assemble 0 (1 : ℂˣ)) (h ℂ 0 1).2.2.2.1` gives
  the group isomorphism in complex rank one. These are determinant
  components on field points, without any assertion of topological
  connectedness of those points.
* `FlagStatement` asks that each space through dimension $m$ have its
  specified dimension, be totally isotropic and be preserved by $\epsilon$,
  and that the induced automorphism preserve `borel` in both directions.
  For every $r^2=d$ in $F$, the two completions are distinct, totally
  isotropic of dimension $m+1$, stabilized by `borel` and exchanged by
  $\epsilon$. On the two-dimensional orthogonal quotient of the last
  common flag space inside its perpendicular, a determinant-one isometry
  preserves each isotropic line. This explains why the common flag suffices.

## Matrix comparisons

`SourceStatement` takes a Galois extension $K/F$ in an independent universe
and any $r\in K$ with $r^2=d$. The change of basis $C$ must be invertible
and satisfy $C^tJC=\mathrm{gram}_K$, where $J$ is
`GroupScheme.OrthogonalMatrix.polarMatrix`. The target requires the split
coordinate map to be injective, multiplicative and determinant preserving
after scalar extension, to send $\epsilon$ to the middle swap $E$, and to
identify Borel membership in SO with upper triangularity in the order
`position`. Its image consists exactly of matrices satisfying

$$A^t J A=J,\qquad
\sigma(A)=\begin{cases} A & \sigma r=r,\\ EAE & \sigma r=-r.\end{cases}$$

For $K=F$ this is the split matrix equation. For $K=F(\sqrt d)$ with
nonsquare $d$ it is the condition on p. 141, since $E^{-1}=E$. The version
for a larger Galois extension follows mathematically by transporting to
$C^{-1}AC$, whose entries must be fixed by the whole Galois group.

`SplitComparisonStatement` requires a multiplicative equivalence to
`GroupScheme.OrthogonalMatrix.orthogonalGroup (Half m) F` with exactly the
entries of `sourceMatrix r` and the determinant-one condition on SO.
The Library model uses row vectors. The same matrices work because $J^2=1$
makes $A^tJA=J$ equivalent to $AJA^t=J$, and in characteristic zero the
quadratic form is recovered from the polar form by dividing its diagonal
evaluation by two.

## Dual and rank-one test

`DualStatement` requires the complex component action to square to the
identity and differ from conjugation by every element of complex SO.
In the standard coordinates, the middle swap inverts just the last
coordinate of the split torus, giving an odd sign change. The discriminant
pullback acts trivially exactly for square $d$ and acts on each Galois
element according to its effect on $r$. The determinant of `standard` on
the semidirect product must equal this sign on the second factor. This
is the matrix realization motivated by §1.5, pp. 19–20 and §E.1, p. 195.
The action comparison omits root vectors and the identification of a
character of $F^\times$ by class field theory.

`BinaryStatement` takes $m=0$ and $r^2=d$ in $F$. It asks for a group
isomorphism from $F^\times$ onto SO whose split matrices are
$D(t)=\mathrm{diag}(t,t^{-1})$ and which transports the component action
to inversion. Indeed $E D(t) E=D(t^{-1})$ by exchanging the two rows
and then the two columns. The following specialization uses the actual
dual and its component action and is conditional on the binary target.

```lean
open Langlands.Endoscopy.EvenOrthogonal
example (h : BinaryStatement.{0}) :
    ∃ e : ℂˣ ≃* dual 0, ∀ t : ℂˣ,
      sourceMatrix (1 : ℂ) (e t).val = binaryDiagonal t ∧
      dualAction 0 (-1) (e t) = e (t⁻¹) := h ℂ 1 1 (by simp)
```

The Galois action in this example is trivial. For the
nonsplit real example one may specialize `h : DualStatement.{0,0}` by
`(h 1).2.2 ℝ (-1) ℂ Complex.I (by simp)` with a local instance of
`Algebra.IsQuadraticExtension ℝ ℂ` from `Complex.finrank_real_complex`.
Complex conjugation then sends the chosen root to its negative.
