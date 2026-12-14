# The norm conjugator over the unramified coefficient field

Let $J$ be the unramified coefficient field, $g$ the underlying rational unit, and $N$ the ordered norm of the twisted entry. `isConj_norm` descends ordinary conjugacy from the specified embedding in the algebraic closure of the p-adic field. First forget the similitude condition on a matching conjugator. The scalar cancellation isomorphism identifies coefficient change with scalar extension from $J$. Then `isConj_of_isConj_tensorProduct` applies because $J$ is infinite and the algebra is finite-dimensional over it.

`normConjugator` chooses a unit $w$ in the algebra over $J$ with $w(1\otimes g)=Nw$. In particular this choice has no similitude requirement. The period computation in `virtualLatticeNorm` gives $\Phi^r(x)N=x$. Hence $\Phi^r(x)w(1\otimes g)=xw$, the identity used to transport a comparison with the rational entry to one with the prescribed descent.
