# The real sign translation on the norm-one division group

Let \(E\) be the totally real field, \(F/E\) the CM extension, and \(A\) the division algebra. The comparison `divisionAdelicTensorUnitsEquiv` identifies the actual adelic points of the division group over \(F\) with \((\mathbb A_E\otimes_E A)^\times\). It uses the affine unit-point equivalence and the adelic tensor equivalence `divisionTensorAdelesEquiv`. In these coordinates the adelic twist is \(x\mapsto\sigma(x)^{-1}\), with \(\sigma\) extended over \(\mathbb A_E\).

Fix a rational \(\delta\) of regular twisted norm. At an infinite place \(w\) of the fixed field of its regular centralizer, `divisionRegularNormSignUnit` is the image of the sign idèle, which is \(-1\) at \(w\) and \(1\) elsewhere. Its square is one, so each adelic character norm of its image is a positive number with square one. The image therefore lies in the actual norm-one subgroup.

Multiplication by this unit preserves the twisted norm fibre and leaves the completion coordinates over \(E\) unchanged away from the infinite place below \(w\). The first assertion follows from multiplying the fixed-field parameters of the fibre. The second follows from `regularNormSignParameter_evaluate_mul`. The centralizer equality `divisionRegularNormSignUnit_mul_twistedCentralizer` transports the equality of embedded centralizers in the tensor fibre to the norm-one group.

The sign translation provides the change of real component used in the cancellation argument of Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, §4.3, Lemma 4.5, (4.10)–(4.12), printed pp. 124–125. The quadratic sign of the idèle at a real \(w\) is computed in `HarrisClozelRegularNormSignLocal`.
