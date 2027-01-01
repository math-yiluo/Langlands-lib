# Geometric isomorphisms of restricted norm-one groups

Let $E/k$ be a finite separable extension and $A,B$ central simple algebras of
equal reduced degree over $E$, with the induced $k$-structures. Write $G$ and
$H$ for the Weil restrictions from $E$ to $k$ of their reduced-norm-one
groups. For a commutative $k$-algebra $R$, `weilNormOneTensor` reads a point
of $G$ as a tensor in $R\otimes_k A$. It uses the affine Weil point formula,
the norm-one inclusion into the units over $E\otimes_k R$, and the inverse
of `UnitaryPoints.tensorEquiv`.

`WeilNormOneComparisonStatement` takes an isomorphism $e$ of the two algebras
after extending scalars from $k$ to an algebraically closed field $\Omega$,
fixing the images of $E$. It asserts the existence of a `LocalGroupIso` from
$G$ to $H$ over $\operatorname{Spec}\Omega$ with the following properties.

* For each $k$-automorphism of $\Omega$, changing the coefficient point by
  that automorphism has the same effect as first conjugating by a single
  $\Omega$-point of $G$, pulled back along the coefficient point.
* For each $k$-algebra map $f:\Omega\to R$, there is an $R$-algebra isomorphism
  agreeing on constant tensors with $e$ followed by $f$ on the coefficients.
  It carries each underlying tensor to the tensor of the corresponding point.

This is the group-theoretic consequence of `RelativeNormComparisonStatement`.
Preservation of relative norms allows restriction to the kernel and norm-one
conjugators account for the geometric discrepancies. Keeping the formula on
arbitrary test rings makes it applicable to dual numbers for the Lie algebra
comparison.
