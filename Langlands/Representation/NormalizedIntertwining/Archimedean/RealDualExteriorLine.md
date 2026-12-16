# Restricting the shifted dual in rank two

`RealDualExteriorLine` concerns `shiftedWedgePair 2 1 (1/2)` on the theta
parabolic whose Lie algebra is upper triangular in the paired coordinates.
It gives a surjective intertwiner to a line on which $Y$ acts by
$-(Y_{00}-Y_{11})/2$. On the kernel the action is $(Y_{00}-Y_{11})/2$.
Here $Y_{ij}$ are entries in the paired basis.

This is a calculation in the coefficient defined in `RealShiftedWedgeModule`.
The proof `realDualExteriorLine` identifies the defining vector space with
its first exterior power after changing to the paired basis. The formula
`exteriorPowerDerivation_apply_ιMulti` has one summand. In the resulting
coordinates the action on a covector $x$ is
$$
-xY + \tfrac12\operatorname{tr}(Y)x .
$$
Since $Y_{10}=0$, evaluation on the first paired vector has a stable kernel
under the Lie algebra. A direct calculation gives both claimed weights.

For compact stability, the kernel is the eigenspace of eigenvalue one for
the paired diagonal matrix with entries $1,-1$. The compact Levi fixes this
matrix under the adjoint action by the normalizer calculation in
`RealPositiveSingletonHead`. Compatibility of the two actions proves
stability. Thus `isGKModule_quotient` gives a parabolic pair module on the
quotient. Evaluation on the first paired vector is surjective and induces
its linear identification with the complex numbers.
