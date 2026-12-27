# Operator descent from supported comparisons

Fix a local parameter and a function $F(s,f)$ on representatives and tests. `WordComparisons` asks for two comparisons on the support prescribed by the representative. Every matching sum of ordered transfers evaluates to $F(s,f)$. For every normalizer word there exists such a matching sum whose value is the normalized intertwining trace at that word, with representative the word component plus the Arthur element.

## The kernel calculation

`WordComparisons.kernelTraces` requires only these comparisons and the vanishing of the central determinant in the even orthogonal case. In particular it needs no decomposition into irreducible summands, packet identification or principal transfer comparison.

* The determinant vanishes on the central relations because it agrees on isomorphic occurrences and vanishes on the central vector. It therefore vanishes on a kernel word's component. The Arthur element also has determinant zero. This proves `Presentation.support_kernel` for tests on the identity component.
* On the prescribed support, the two comparisons identify the word value with the value of the corresponding word in the whole presentation. The latter word represents the unit of the whole normalizer. Its Weyl part is trivial and its two Arthur shifts cancel, leaving the original component class, which is zero. `Operators.value_eq_of_word` therefore identifies all these values on identity-component tests. This step does not assume that $F$ descends to the component quotient.
* Normalized indicators of compact open subgroups in the identity component are among these tests. `ActionLaws.descent` converts the resulting equalities into triviality of the kernel on every inducing class.

## Consequences for a mixed parameter

`SupportedTests` adds the identity-parabolic geometry, principal comparison, action laws, irreducible lists away from the specified whole presentation and the positive-degree, regularity and opposite-component vanishing conditions in the even orthogonal case. Assuming dimension preservation under conjugate duality, `central_det_evenO` computes the central determinant from the even degree. `SupportedTests.splitting` supplies the missing whole list by evaluation at the identity. `SupportedTests.tests` gives `DescentTests`, using the whole word also for the opposite-component vanishing of the reference values. No values of $F$ outside the prescribed support enter this conclusion.

`SupportedTests.selected` gives `SelectedMixed` if a normalized presentation with a positive number of linear factors is supplied whenever the parameter fails the distinct good condition. These are conditional deductions from the normalized distributions of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.6 and 1.10, especially pp. 29–32. The analytic comparisons, the operator laws and the other geometric and splitting inputs are hypotheses.
