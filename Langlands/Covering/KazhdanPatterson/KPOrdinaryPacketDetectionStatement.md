# Detecting a summand in the ordinary discrete expansion

`KPOrdinaryPacketDetectionStatement` is an internal reduction for the rank-two comparison. It uses a full orthogonal decomposition of the canonical ordinary discrete spectrum and assumes `KPRankTwoLocalResidualStatement` for noncuspidal summands.

Fix a Hermitian outside system. On the cover side the matching indices carry local admissible representations with the specified central scalar actions, with irreducibility at every selected place for one distinguished index. Each index also has a real label and a manifold square trace. For every label, anti-genuine finite product test and manifold test, assume a discrete cover word expansion whose matching weights are zero off that label and otherwise equal the product of the finite characters times the manifold trace. Suppose an ordinary operator with fixed outside level and trace-class discrete compression gives the same word traces up to a `LineTrace` difference.

The conclusion selects a member of the ordinary decomposition with the specified outside Hecke action and isobaric parameters. Its compression weight has strictly positive real part for some test at the distinguished label. The singleton index type satisfies `KPCommonLinearSpectrum`. If the selected weight for all tests factors at one label into a unit phase, a finite test value and a manifold square trace, then the resulting finite test values satisfy `KPDiscreteSquareComparison` against the cover characters.

The statement leaves the construction of matching operators, the `LineTrace` identity and the factorization of the selected weight as separate inputs.
