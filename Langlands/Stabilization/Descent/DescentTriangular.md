# Uniqueness of the inner family and the component criterion

The argument in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.3.4, p. 790, determines the inner distributions from the expansion of VII.3.3. `DescentTriangularStatement` first formulates this argument for an arbitrary family and then applies it to the two component conventions in VII.3.2, p. 789 and VII.5.8, pp. 828–830.

## Uniqueness on good parameters

For a family $d$ of distributions at quasi-split inner occurrences, `sum` adds the weighted transfers of the child values in the norm fibres and the principal value when present. `Matches` requires this expansion to equal the invariant distribution when $S(\mathcal X)\subseteq V$ and the parameter is outside the exceptional set.

Assume the root comparison of VII.1.7(3), p. 765, and exclusion of inner occurrences from the particular triplets. `Below n` asserts the resulting uniqueness for every number field, system and such family at inner occurrences of simply connected dimension strictly below $n$. The statement gives the step from $n$ to $n+1$. It then asserts that a matching family equals the recursively defined `P.SA` on all good inner parameters and that its expansion equals `P.AE` at all good parameters, including exceptional ones.

## Application to the two powers

`Realizations` requires compatible chamber and torus coordinates with finite eligible fibres at each good nonexceptional parameter. At every normalized pair and test it requires the rational geometry, arithmetic comparisons, covering and local germ data of `DescentCorrection` and the strict nonstandard induction hypothesis. The centralizers and outside places come from the same system throughout. The statements for the intermediate comparisons are explicit premises.

With these inputs, the reciprocal comparison family `DescentReciprocal.value` matches. Hence the recursive `P.SA` equals this family on the good locus and is stable there. The recursive `P.AE` equals the invariant coefficient on the good nonexceptional locus. This calculation uses VII.5.1 (pp. 812–813), VII.5.8–9 (pp. 827–833) and VII.8 (pp. 916–922).

Finally, the original `P.VII33Statement R D`, with the positive component power, is equivalent under the same hypotheses to the following condition at **every** good inner occurrence and parameter. The fixed geometric component group has order one or the original auxiliary distribution vanishes. This implication uses uniqueness across the system. Cancellation in one particular norm fibre would not by itself imply the condition. The statement does not assert that all the required geometric realizations exist or that the condition holds in general.
