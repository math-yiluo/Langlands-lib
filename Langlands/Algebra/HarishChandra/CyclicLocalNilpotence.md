# Local nilpotence on a cyclic Lie module

The submodule `locallyNilpotentSubmodule T` consists of vectors killed by some power of \(T\). If the adjoint of a Lie algebra element \(X\) is nilpotent, the submodule for its action is Lie-invariant. Commuting the action of \(X\) with the action of \(Y\) introduces one adjoint bracket \([X,Y]\). If \(a\) adjoint steps kill \(Y\) and \(b\) action steps kill \(w\), then \(a+b\) action steps kill \(Yw\).

`cyclicLieSubmodule_le_locallyNilpotentSubmodule` applies this invariance to a cyclic generator killed by a power of \(X\). `sl2PrimitiveWeight_exists_nat_of_lowering_pow_eq_zero` takes the last nonzero vector in the lowering string of a primitive vector. The \(\mathfrak{sl}_2\) raising formula at the next power identifies its primitive weight with the length of the string.
