# Proof of the central comparison step

The theorem `centralComparisonLaws` proves `CentralComparisonLaws`, stated in
`CentralComparisonStatement`, following Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, III.7.4(3)–(4), pp. 404–405. It uses
`equisingularComparisonLaws` (module `EquisingularComparisonProof`),
`sourceStabilityLaws` (module `SourceStabilityProof`), `testInjection`
(module `Expansions.CoefficientLawsProof`), `classSeparation` (module
`Expansions.RigidityProof`) and `U_finite` (module
`Expansions.LatticeLawsProof`). The proof first establishes the conditional
comparison at each distribution admitting a `CentralPair`, for all
coefficient classes and for the integral itself, and then deduces the
measured comparison under the span hypothesis.

## Comparison before expansion

`on_support` applies `equisingularComparisonLaws` to the regular identity and
the assumed equisingular expansions. `sourceStabilityLaws` removes the Haar
lines. On each rational equisingular fibre the difference of the two maps
is zero, so its kernel contains their sum `equisingularSupport`.
By `CentralTranslation.source_mem` and the genericity assumption, the
translated distribution lies in this sum near one off the walls. Hence at
any test $f$ the two translated integrals $u,w$ agree there. At a strictly
larger Levi the second clause of local induction gives equality on its
geometric submodule, containing each value of the intermediate coefficient.
The corresponding terms agree for all parameters.

## Subtraction and separation

Fix the two expansion representatives $g,h$ at $f$. The lemma `cancel`
adds $g\sim u$ and $w\sim h$. Every point of the admissible domain for
$c>0$ is off the walls since $c d(a)\geq 0$. Thus near one on that domain
the error $(g+w)-(u+h)$ equals $g-h$. This gives $g-h\sim 0$ with the
same exponent and bounds.

Write $x,y$ for the unshifted values in invariant and endoscopic order.
`separate` removes the greatest index from each finite sum. The remaining
sums agree by `lower`. After cancellation of the common intermediate term,
$k=g-h+(y-x)$ has germ the difference of the two tested maximal terms.
It therefore belongs as a germ to the one space $U_{J_{\max}}$, and
$k\sim y-x$. `classSeparation` applies because the degree is positive and
the chart gives the bound by the coordinate radius. It gives both zero germ
for $k$ and $y-x=0$.

## Conclusion

Applying this at every test yields equality of the unshifted distributions
(`compare_test`). The maximal tested germs agree at every test, so `U_finite`
and `testInjection` give equality of the tensors with distribution factor
modulo the annihilator; the other tensor equalities are supplied by `lower`
(`compare_pair`). Finally the kernel of the difference contains the span of
all generators admitting a pair. Under the span hypothesis it contains
`sourceGeom M`, and `sourceStabilityLaws` restores the measured comparison
`EndoscopicWeightedIdentity` on the whole geometric submodule.
