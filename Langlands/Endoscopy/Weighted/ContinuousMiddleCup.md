# The logarithm cup on the intermediate torus complex

This module supplies a criterion for `TorusEnlargement.FiniteNatural`, used in the computation of the inverse pairing in Mœglin–Waldspurger I.6.3 and the constant of Waldspurger §5.4. The construction is internal to the comparison by two enlargements.

Start with the logarithm cup on the full enlargement. On the geometric side restrict the degree-zero group to the original group via \(u\mapsto(u,1)\). On the dual side `middleExp` keeps the logarithm complex and drops the auxiliary component of the degree-one exponential. Its surjectivity follows from surjectivity before projection. This gives the dual cochain enlargement paired with the geometric point enlargement.

## Evaluating the larger kernel

`AuxiliaryLogs` supplies an invariant subgroup of the degree-one logarithms lifting every auxiliary point \((1,b)\). Its periods must evaluate trivially on every \((u,1)\). A period \(a\) of the projected exponential has image \((1,b)\) before projection. Divide \(a\) by an auxiliary logarithm of this image to obtain a period of the full exponential. Evaluate this full period on \((u,1)\). Any two choices differ by an auxiliary period and hence give the same result. This proves `evaluate_eq` and allows the use of products of representatives to prove multiplicativity.

In `cup`, stability of the subgroup allows conjugate representatives in the equivariance calculation. The evaluation in the opposite degree is unchanged. For the differential, the image of a full period is already a valid representative. `adjoint` then uses the identity on the logarithms to prove the two period identities for the geometric inclusion and dual projection.

## Continuous normalization

`Normalized` requires that the supplied pairing **on the intermediate complex** agree on locally extendible cochains with the pairing of `ContinuousLogPairing` for this cup and `localPhase`. This is a hypothesis about which pairing is used. `finiteNatural` proves compatibility with evaluation on the **full enlargement**. Extension of the geometric cochain is recovered by projection, and dropping the dual point leaves the dual cochain unchanged. The action tests for the full pairing come from the given extension data. Apply `LocalLogs.natural` to the period adjunction, then compute the continuous pairing at these cycles. This does not assert agreement for a dual Weil cochain that has no locally constant extension.
