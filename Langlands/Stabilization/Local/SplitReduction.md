# The completely split fibre in the reduction of X.3.7

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.7, pp. 1170–1171, use the number field lemma of X.3.6
to multiply the distinguished local term by the degree of a finite
Galois extension. `SplitReduction.Statement` isolates the extension,
counting and cancellation in (1) on p. 1171.

Take the tested class `A` of `TestedPlaces` over a number field \(F\)
and an index \(i\) of its level. A `Prescription` gives local Galois
extensions of degrees at most \(d\) on an enlarged finite level and
at all infinite places. At \(i\) it requires an isomorphism with the
original completion over that completion. `Realized` asks for the
degree bound \(d!\) and the prescribed completions at every place
above each of these places.

For every Galois realization \(K/F\), require a tested system `B` over
\(K\) with a `Comparison`. Every actual place above \(i\) must occur
in its level. At those places the ordinary and changed evaluations of
the two systems must correspond by a common nonzero scalar at each
place. At all remaining indices of `B`, assume the agreement of
ordinary and endoscopic weighted integrals on the contributing
representatives as in `TestedPlaces.Data.Agrees`.

Under `UniformExtensionStatement` and the named results of
`TestedPlaces`, there exists such a realization with exactly \([K:F]\)
places above \(i\). At each of them the ratio of transferred epsilon
to transferred constant term is the original ratio \(r_i\). The sum
of the ratios over the new level is \([K:F]r_i=0\). Both \(r_i\) and
the original changed evaluation vanish.

In X.3.7 the other prescriptions split the torus containing the regular
element. The authors use nonelliptic descent for the nontorus case and
invoke the split torus case in the subsequent remark. Choosing those
prescriptions with the required ramification control, realizing the
tested comparisons by base change and furnishing the local weighted
equalities remain separate from this implication.
