# The other simple sites of an elliptic parameter

`CompanionSupportStatement` is a sufficient condition for the shorter
family identity in the elliptic case. It uses the supplementary comparison
in the global classification argument, in particular the second simple
site in Arthur, *The Endoscopic Classification of Representations*,
§8.1, pp. 445–446. It also treats the two unitary embeddings using the
paired comparison in `LateUnitaryPair`. The application is to the support
part of Arthur, Theorem 1.5.2, and Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, Theorem 2.5.2.

Fix the actual class expansions, simple family and a distinguished simple
site $d$. Assume lower support, separation, injectivity of the class label,
ellipticity and specialization of the family. `CompanionInputs` allows
three ways of treating the other sites.

* The determinant singles out $d$ by nontriviality or odd degree.
* In even degree and at trivial determinant the two sites have the common
  image and spanning property of `Late.Siegel.Pair`. The supplementary
  comparison concerns the second stable form divided by its outer order.
* For `Late.Siegel.UnitaryPair` both embeddings are kept. The supplementary
  comparison concerns the second form itself and is required only in even
  degree.

`CompanionTest` requires leading tests, the supplementary relation and a
tensor series for the first factor and the second contribution on the
common image. Either the first factor has a nonzero value, or one has a
test in the kernel of restriction where the prediction is nonzero and the
actual first stable value is a scalar multiple of a first-factor value.
This last alternative allows a kernel test as in `LateDualTest`.

Taking the two comparison implications and `LateSupplementRowsStatement`
as premises, the result gives zero stable forms on the symmetric tests
at all other simple sites. It gives `RemainingForms` for any subset of
these sites. All product sites remain. This implication requires the
specified transfer, comparison and detection data. It neither determines
which arithmetic site to retain nor proves its multiplicity formula.
