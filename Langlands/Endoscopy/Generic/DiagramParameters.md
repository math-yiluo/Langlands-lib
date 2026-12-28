# Regular tangent parameters on finitely many diagrams

Work over a nonarchimedean local field $F$ of characteristic zero with
algebraic closure $K$. Fix an ordinary context for connected reductive
$G,S,H$ over $F$. Write $X,Y,Z$ for the embedded tori of a diagram $d$ and
$b\colon X\to Z$, $a\colon Y\to Z$ for its two isomorphisms.

`ToralTriple d y x z` consists of tangent vectors in $X,Y,Z$ mapping to
$x,y,z$ respectively, such that the first and second vectors both map to
the third under the differentials of $b$ and $a$. All three ambient Lie
elements must be regular. The marked points of $d$ can be different.

`DiagramParametersStatement` has the following conclusions.

* Every such triple gives an ordinary diagram at $(y,x)$.
* There is a finite list of diagrams such that every ordinary diagram
  has its three Lie elements carried into a triple on a list member by
  rational conjugations in $G,H,S$.
* For the same list, assume `OrdinaryGeometry` for $D$, a source kernel
  satisfying `IsKernel` and ordinary kernel comparison with the chosen
  target kernel. For $y$ in the rows of $D$, the image relation at $(y,x)$
  holds exactly when rational conjugates of $y,x$ occur in a triple on a
  list member for some $z$. The factor is unchanged under arbitrary
  rational conjugation of these two arguments.

This derived parametrization supports uniform comparison on the tori in
ordinary Lie transfer near the identity for AGIKMS, Appendix D.3,
pp. 183–185. It does not assert disjointness of the parametrizations.
