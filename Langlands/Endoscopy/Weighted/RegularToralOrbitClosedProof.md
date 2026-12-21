# Closed rational adjoint orbits of geometrically regular toral Lie vectors

`Langlands.Endoscopy.Weighted.RationalLie.regularToralOrbitClosed` proves
[`RegularToralOrbitClosedStatement`](RegularToralOrbitClosed.md). Let $G$ be
an affine connected reductive group, locally of finite type over a
nonarchimedean local field $F$ of either characteristic. If $x\in\mathfrak g(F)$
satisfies `IsRegularToral G x`, then its $G(F)$-orbit $O$ is closed in the
module topology of $\mathfrak g(F)$. The extension witnessing regular
torality can be arbitrary, as in `IsRegularToral`.

The proof applies
[`regularToralOrbitClosed_of_inputs`](RegularToralOrbitClosedReduction.md)
to three theorems in the same namespace. For $y\in\overline O$, take $V$ to
be the generalized zero eigenspace of $\operatorname{ad}y$. The Fitting
decomposition makes $V$ transverse to the orbit directions at $y$.

* [`adjointSlice`](AdjointSliceNeighbourhoodProof.md) shows that rational
  translates of $V\cap M$ fill a neighbourhood of $y$ for every neighbourhood
  $M$ of $y$. Since $O$ is invariant, $O\cap V$ therefore meets every such $M$.
* [`regularToralSemisimple`](RegularToralSemisimpleProof.md) gives a polynomial
  $N$ with $N(0)\ne 0$ and $(\operatorname{ad}x)N(\operatorname{ad}x)=0$.
  This identity holds throughout $O$. On $V$, the restriction of
  $\operatorname{ad}y$ is nilpotent, so $N$ evaluated on it is invertible.
  Invertibility persists near $y$ by continuity of the determinant. Thus all
  points of $O\cap V$ sufficiently near $y$ commute with every element of $V$.
* [`regularToralCommutingFinite`](RegularToralCommutingProof.md) gives only
  finitely many points of $O$ commuting with $x$. Conjugate one of the nearby
  points of $O\cap V$ back to $x$. The same conjugation sends all those points
  into this finite set.

Hence $y$ lies in the closure of a finite subset of $O$. The module topology
is Hausdorff, so $y\in O$.
