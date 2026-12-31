# Haar comparison on the target components of regular transfer

The ordinary terms of the stable sum in Arthur, *A stable trace formula I*, §1 pp. 17–21, are quotient integrals. In comparing that sum with regular transfer on a component (§4 p. 64 and §10 pp. 139–140), one can specify the normalization in terms of Haar measures before passing to the quotients.

`HaarFamily.TargetMeasures` compares the target ambient measure with the measure of the given Haar family under identification of components. It compares the two centralizer measures after pushing them into the ambient group. The second requirement applies only to regular points occurring at the given place in the chosen stable class.

`TargetMeasures.uses` transports the local Weil formula to the target component. The closed centralizer embeds measurably, so equality of the pushed measures determines the centralizer measure. Substituting the ambient measure then gives `Argument.UsesHaar`. `TargetMeasures.factor` applies the result at every chosen factor using normalization on the original lifts. The equalities of the two input measures remain hypotheses.

`simultaneous_choice` constructs one factor choice for all represented components. Choose one ordinary lift, use regular coverage to obtain arguments over it, then use the geometric conjugacy of the regular lifts. The same arguments work over the chosen point of every represented component and are coherent.
