# Iterating centralizers inside a power centralizer

`kpCentralizerStep S e` is the intersection of the subalgebra $S$ with the centralizer of $e\in S$ in the ambient algebra. `kpCentralizerStepEquiv` identifies it with the intrinsic centralizer in $S$ by keeping the same underlying element.

`kpJointCentralizer_induction` applies to a property of embedded subalgebras that holds for $S$ and persists upon centralizing one idempotent. It gives the property for the joint centralizer in $S$ of a finite family of pairwise commuting idempotents. Induct on the finite set of indices already used. Commutativity puts the next idempotent in the previous intersection, so one further step imposes precisely the new commutation condition.

`kpPowerCentralizer_induction` applies this argument to the projectors of `kpPowerCentralizer`. Under the first assumption of Mezo, with the dimension bounded by the prescribed rank, a primitive $n$th root of unity in the field and $n$ nonzero there, it passes the property from the centralizer of a semisimple $x^n$ to that of the invertible $x$. The projectors commute with the power since they commute with the root. Orthogonality in both orders gives the required pairwise commutativity.
