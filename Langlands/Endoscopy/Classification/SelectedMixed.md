# Determining a mixed packet from one choice of induction

This is a local deduction for the mixed step in the parameter induction of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10. The criterion works at any key. It separates the comparisons over **all** self-dual presentations from the choice of **one** proper induction for the subsequent unitarity argument.

## Recovering assignments

Given [mixed test comparisons](GeneralStep.md) for a function $F$ and the geometric conditions at the identity parabolic, `MixedTests.descend` gives [descent tests](DescentScalar.md). In particular the identity presentation recovers the table distribution. A packet with distribution $F$ therefore matches the table, by [packet determination](OperatorTests.md).

* In `MixedTests.isolated` the function is the normalized provisional value. Its isolation coefficients give a packet with this distribution by Fourier inversion. This proves its assignment and produces an isolated row.
* In `MixedTests.induced` the function is the normalized trace of a component action on one proper induction. The distribution formula holds for every simultaneous marking. Each marking therefore matches the table, yielding an induced row when the parabolic model is normalized.

## Choosing the proper induction

`SelectedMixed` requires identity-parabolic geometry. At a distinct good key it uses operator tests alone. Otherwise one can supply either of the following.

* Operator tests and a self-dual presentation with at least one linear block and normalized parabolic model. Compatibility from the distributional intertwining relation gives the assigned decomposition for this presentation.
* A proper induction with normalized parabolic model, component action and mixed test comparisons for its action trace. The induced row above gives an assigned decomposition using the restriction of the marked characters. No self-duality hypothesis on the inducing blocks is used in this alternative.

`SelectedMixed.consequences` gives descent tests in every case and normalized induction outside the distinct good case. `LocalSystem.selected_relations` adds the table presentation and the sign property of the pairing. It gives the local relations, the even action, constancy of the pairing on labels and the scalar intertwining relation, retaining the normalized induction for use with positive forms. The hypotheses still require geometric comparisons, descent laws and initial finite splittings.
