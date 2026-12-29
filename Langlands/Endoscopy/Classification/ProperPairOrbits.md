# General linear tests for ordered orbital descent

This is a criterion for descent in the ordered character relation of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.6 under the induction of §1.10. It applies to one changing ordered factor, positive or negative. It uses `OrderedCuts` at the original and residual representatives.

## Reversing the evaluations

`SliceChart.glTest` evaluates an ordinary constant term against a residual distribution, leaving a test on the GL product. By the algebraic Fubini theorem for distributions on Schwartz–Bruhat tests, applying the inducing character to this test gives the residual distribution evaluated on the descended full test.

For a distribution on the pair of lower factors, `FactorPair.glTest` first fixes the transported test on the unchanged factor in the tensor product. This leaves a distribution on the changing lower factor. Transport it along the residual key equality, then use `SliceChart.glTest` on the changing upper test. The two cases use the corresponding arguments of the tensor map. `FactorPair.theta_glTest` proves that applying the inducing character now gives the original pair distribution evaluated on the tensor produced by `FactorPair.send`.

## Comparison

`PairOrbits` fixes a Levi cut and Weyl term. For each regular residual parameter it uses a family of GL distributions detecting the source inducing character, meaning that their common kernel is in the kernel of that character. The two product formulas identify the Levi orbital rows separately with GL evaluations on the tests just constructed. The factor formula includes a linear map `twist` from the factor GL test space to the source GL test space.

For an upper orbital match, `OrderedCuts.Descent` expresses both Levi rows by the same finite combination of upper orbital rows. Thus each GL distribution kills the difference of the source test and the transformed factor test. Detection gives equality under the source inducing character. If the factor inducing character equals the source character composed with `twist`, reversing the evaluations yields the lower orbital match. Placement together gives the residual support needed to use `OrderedCuts.Realizes` at the lower key. `PairOrbits.matching` uses this and the upper realization to descend matching for the prescribed embeddings.

Finally `PairOrbits.descent` combines the comparison with `FactorDescent.of_pair`. The two product formulas, detection, Levi descent, realization of the orbital matching relations and the character twist identity are inputs. The packet hypotheses are compatibility at smaller keys and a realization at the changing factor when its degree is full and the upper component class is zero.
