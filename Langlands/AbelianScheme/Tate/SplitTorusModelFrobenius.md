# Arithmetic Frobenius on the Tate module of a split torus model

For a finite field $F$ of cardinality $q$ and an extension $k/F$, `arithmeticFrobeniusTest` is the endomorphism of $\operatorname{Spec} k$ over $F$ induced by $x\mapsto x^q$. Its $n$th power comes from $x\mapsto x^{q^n}$ by composition of ring homomorphisms.

`modelTateAction_arithmeticFrobeniusTest_splitTorus` proves that under any identification of a commutative group scheme over $k$ with a split torus model pulled back from $F$, the corresponding action on the rational prime-adic Tate module of sections is multiplication by $q$.

By naturality of the affine global sections isomorphism, the test morphism raises global sections to the $q$th power. The description `splitTorus.pointsEquiv` of split torus points by tuples of units is natural for precomposition, so the action on the point group is the $q$th power map. The multiplicative equivalence identifying sections with model points preserves powers. Finally `rationalPointMap_of_pow` computes the induced map of any such power operation. On the integral Tate module the claim holds by evaluation at each torsion level. On the rational Tate module it follows by induction on tensors and additivity in the second factor.
