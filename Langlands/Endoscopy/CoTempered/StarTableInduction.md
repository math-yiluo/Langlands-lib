# Normalized induction on the direct sum of packet table labels

Fix a label and a twist index, hence one general linear representation in `TableJacquetData`. For each selected Levi of the corresponding rank and each residual irreducible label, `FiniteInduction` requires a finite filtration with simple factors of the normalized induction of the external tensor product in `TableLevi.induced`.

`StarTableInductionStatement` says that this condition and `TableJacquetData.Tower` give a unique linear endomorphism over the natural numbers of the finitely supported vectors on `TableIrr`. Its column at a residual label counts Jordan–Hölder multiplicities in those normalized inductions, with zero entries for absent parabolics. No existence of a parabolic above every group is assumed.

This is the induction counterpart of `StarJacquetAction` for the derivative calculus in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7 and Appendix C. It supplies the operator used by the lifting implication in `StarTableLift`. It does not assert the commutation formula with the Jacquet operator.
