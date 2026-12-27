# Word comparisons from reflection pairs

This module gives a criterion for the [word tests](WordPacket.md) used in the local degree induction. The intended application is to (A-LIR) of [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.10, pp. 29–31, with the determinant action for full even orthogonal groups in Remark 1.6.2.

`ReflectionTests` retains the comparisons on supported tests, the principal transfer identity, the identity geometry at length zero, the normalized unit, the residual extension at length zero and the normalization and product tests at positive length. In the even orthogonal case its additional hypotheses are second countability, opposite-component vanishing on the generators of the whole presentation, and `SignedPairs` on every positive-length presentation. The latter includes a character realizing the sign on the two components, determinant zero on the central relation, and [reflection pairs](WordDeterminant.md) for that character.

## Empty presentations

There can be different identifications of residual blocks even with no general linear factors. `EmptyGeometry.signedPairs` identifies the residual key with the target, then uses evaluation at the identity and the empty tensor product to identify the residual model with the induced representation for each supported class. Given the even action, start with the twisted induced representation, apply the twist of inverse evaluation, use the inverse of the equivalence realizing the determinant twist on the model, and evaluate into the induced representation for the partner. The label law of the permutation identifies the intervening models. There are no general linear reflections to check.

## Descent and vanishing

Assume the dimension is unchanged by conjugate duality, the degree is positive, and smaller packets satisfy the second endoscopic character relation and have constant pairing on label fibers. `ReflectionTests.descent` obtains the action laws from the residual extension in the empty case and the product tests applied to the smaller packets otherwise. The [kernel trace calculation](SupportedDescent.md) then gives descent without the opposite-component tests.

Second countability supplies regularity of Haar measure. Descent for the whole presentation and its identity geometry now give the whole model, so [the generator criterion](FiberGenerators.md) supplies the even action. The construction above handles every empty presentation. At positive length use the given pairs. In both cases the permutation cancellation in `ReflectionPairs.vanish` proves the required vanishing for every word, finishing `ReflectionTests.wordTests`.

`LocalSystem.wordAt_of_reflections` applies this criterion in the non-tempered range. Non-temperedness forces positive degree, the tower strings supply the dimension identity, and the smaller `WordPacket` conclusions supply both residual hypotheses. The comparisons and positive-length pairs remain inputs.
