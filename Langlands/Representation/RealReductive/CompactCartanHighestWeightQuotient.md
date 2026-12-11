# Compact highest-weight quotient

For a dominant analytically integral compact weight \(\nu\), the evaluation \(n_\alpha=\nu(\alpha^\vee)\) on each simple compact coroot is a natural number. If \(x\) has highest weight \(\nu\), the lowering power \(F_\alpha^{n_\alpha+1}x\) has weight \(\nu-(n_\alpha+1)\alpha\).

The \(\mathfrak{sl}_2\) raising formula kills this vector at \(\alpha\). For any other positive compact root, commuting its operator through the lowering powers gives zero or a bracket in the root space of \(\beta-\alpha\). Simplicity makes this root positive when the bracket is nonzero, and reducedness excludes \(\beta-\alpha=\alpha\). Induction then shows that the other positive root operators kill the lowering power as well.

`compactCartanSimpleLoweringSubmodule` sums the enveloping orbits of these vectors. In the compact Verma module, ordered PBW places each orbit strictly below the original highest weight in the grading of the chosen chamber. The highest vector therefore survives in the quotient of its cyclic submodule. The simple raising and lowering operators have nilpotent adjoint actions, and a power of each kills the quotient generator. `exists_integrable_compactCartanHighestWeightModule` applies cyclic local nilpotence to obtain these operators' local nilpotence on the entire quotient.
