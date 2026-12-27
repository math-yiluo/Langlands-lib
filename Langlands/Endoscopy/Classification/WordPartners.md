# Determinant partners at smaller keys

This is a degree induction for the determinant convention of [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Remark 1.6.2, pp. 22–23. It uses the scalar and distributional intertwining relations of §1.10 at strictly smaller keys. The [argument at the target degree](WordReflection.md) can then use determinant partners over all proper residual packets before establishing the target relations.

## From classes to occurrences

`ClassReflection` requires the [reflection comparison on classes](../CoTempered/MixedAllDeterminant.md) for each determinant twist and action on the residual packet. At a positive-length presentation of an even orthogonal key, the residual key has the same kind. Suppose it has a determinant action and the target central representative has zero determinant. `ClassReflection.signedPairs` evaluates the comparison at the supporting classes of each occurrence and its partner. The component of a good reflection is the generator at its first inserted place, so the specified sign is exactly the one required by `SignedPairs`.

## Using the scalar relation

`Scalar.residualLetter` uses a marking and a splitting supplied by the scalar relation. The operator for the letter at $s$ acts on each inclusion by the packet character at the padding of $s$. Restriction identifies this value with the same residual character on every summand of the induced space over the given occurrence. The sum of inclusions composed with projections is the identity, hence this is the scalar on the whole induced space.

`ReflectionPairs.generatorTests` applies this calculation at zero and at the residual generators. The two scalars over partners differ by the determinant sign because padding preserves the determinant. Good reflection letters have the assumed covariance. For a test supported on the opposite component, the twisted trace then changes sign under pairing. Summing over the permutation gives zero, allowing repeated labels. This argument only concerns the letters needed for the generator criterion.

## Degree bound

`evenAction_below` assumes a trivial endpoint, invariance of block dimensions under conjugate duality, and the distributional relation, scalar relation and constancy on fibers at every key below a given bound. At each positive-degree even orthogonal key below that bound it also assumes regular Haar measure and a `ReflectionStep`. This last condition allows either generator tests at the whole presentation or a choice of one positive-length presentation with `ClassReflection`.

At degree zero use the endpoint action. In the second branch at positive degree, the induction hypothesis gives an action at the residual key, hence pairs and the generator tests just proved. In either branch the distributional relation identifies the tests with packet generator vanishing. The [criterion for repeated labels](FiberGenerators.md) recovers the even action. No intertwining relation at the bounding degree is assumed.
