# Faithful actions on the dual rational Dieudonné module

For a rational algebra acting on an abelian scheme, `VirtualWitt.dualRepresentation` acts on the linear dual of the rational Dieudonné module by precomposition with pullback. Both operations reverse composition, so their composite gives a left action. `dualAction` extends it over the Witt fraction field.

`dualAction_injective` proves that this extended action is faithful whenever the original action is faithful. Flatness preserves the injection into rational endomorphisms after extending coefficients. The map on the original rational module is then injective by `pullLinear_injective`. Evaluation by dual vectors separates points, so equality of the dual operators gives equality of the original operators.
