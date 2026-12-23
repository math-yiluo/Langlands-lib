# Weighted transfer at fixed Levi labels

In the proof of Mœglin–Waldspurger, *Stabilisation de la formule des traces
(tordue)*, vol. II, X.5.8, pp. 1217–1218, the second term for a proper Levi
uses the endoscopic weighted character on the stable discrete parts of its
endoscopic groups. The proposition in X.4.9, p. 1202, identifies each such
value with an invariant weighted character on a transfer. The question here
is how these individual comparisons sum at a fixed pair of target labels.

`LeviEvaluation` specifies the data for a finite evaluation at one test and
one pair. For each active index $i$ the value used is

$$
  W_i = \sum_{l\in\Lambda}\int_{Q_l} r_l(x) I_{i,l}(x)\,d\mu_l(x).
$$

This is `GlobalWeightedCharacter.value` from X.4.9 (1). Integrability is
required for every term used. The linear map `eval` sends $a$ to
$\sum_{i\in A}W_i a_i$ for the specified finite set $A$. Each member of
$A$ must be visible at the specified compact types. This is a statement
about such evaluations. Applying it to an actual weighted character requires
identifying the local values, measures and factors and justifying the choice
of a sufficient finite set for that test.

`DiscreteSource.MapsTo` uses both the infinitesimal character relation and
spherical transfer. `WeightedComparison` assumes the X.4.9 equality on each
matching source pair, with the transfer given by its coefficient row. Values
on other pairs are discarded by `restrictValues`. The identification of the
input values with the endoscopic formula X.4.9 (3) belongs to the application.

`AdelicWeightedTransferStatement` assumes the transfer and smaller-group
hypotheses `B.Inputs N` and an admissible set of places $V$. For each datum
at that level it asserts finite support of the restricted values and a
`HasSum` equality with the evaluation of `transferredPart`. It also equates
`weightedEndoscopic`, the positive sum to be subtracted in term (2), to the
evaluation of `B.atPair`. Both sides use the global coefficient `B.weight`.
The finiteness concerns the pairs contributing to this evaluation. The entire
fibre of the map on labels need not be finite.
