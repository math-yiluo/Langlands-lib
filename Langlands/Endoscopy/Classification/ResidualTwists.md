# Determinant twists in residual induction

This is a consequence of the [full constant-term formula](../ECR/ParabolicDescent.md) and the [determinant action on character tests](../ECR/DeterminantTests.md). It concerns the component restriction in (ECR2) of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6, pp. 19–22.

Suppose $I$ is the matrix of formal characters in an `Induction` datum. For determinant twists $s$ and $t$ at the residual and ambient groups, `det_commutes` gives
$$
I(s\pi)=t_* I(\pi)
$$
provided the ambient tests split by component and the ambient characters are linearly independent. The statement applies to every residual irreducible label, even outside the residual packet.

For a test on component $d$, `rest_onComponent` puts each residual term of its constant term on component $d$. Indeed the constant-term support condition only uses values of the ambient test on the same component as the residual point. Twisting the residual character therefore multiplies each term by the same parity sign as twisting the ambient formal character. Splitting an arbitrary test into its two components gives equality on every test, and independence gives the matrix identity.

`HasDetAction` asks for a permutation of occurrences realizing the label and pairing rules at an even orthogonal parameter. It follows from the model-level `EvenAction`. In a [proper presentation](ProperInduction.md) the residual and ambient groups have the same kind. Given both packet actions, `twists_of_actions` obtains the full `TwistComparison` using [component restrictions](LocalAubertReference.md) and [local independence](LocalIndependenceProof.md).

`ResidualTransfer` records these action hypotheses for a nonselfdual one-pair presentation along with its normalized parabolic model, unmarked splitting, constant term and transfer tests. `residualInput_of_transfer` assembles [residual induction input](ResidualInduction.md) from this information, pair removal and normalization for self-dual presentations. The argument supplies the commutation of determinant twisting with induction. It assumes the two packet actions and the underlying transfer formulas.
