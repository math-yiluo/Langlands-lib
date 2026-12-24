# Restriction of rational classes for ordered induction

`PacketTable.Transfers.OrderedRestrictionStatement` gives a sufficient
condition for the measured extension identities in
[OrderedDescent](OrderedDescent.md). It treats the case in which each
Levi parameter on the common regular locus lies over a single ambient
parameter. It allows changes of representatives in all three groups.

The geometric motivation is the comparison of transfer factors before
Lemma 6.1 of Hiraga, *On functoriality of Zelevinski involutions*, p. 1642.
The relative comparison uses the Levi bifactor of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.1–2 and
I.3.3, pp. 28–33 and 60. The finite list criterion below adapts the
[principal comparison](LocalPrincipalGeometricInduction.md) to the ordered
product of two endoscopic factors.

## Rational class data

Fix the measured presentations of the three ambient rows for each
regular parameter. For a term of weight \(w_j\) and orbit \(A_j\),
`Measured.coeff` is \(w_j/d(A_j)\), where \(d\) is the discriminant
multiplier used in the normalized orbital value. `SameOrbit` requires
equal multipliers and a measure-preserving measurable equivalence of
centralizer quotients identifying their orbit maps.

`OrderedCuts.Restriction` asks, for each Levi parameter at each Weyl
index, for measured presentations of its three rows and extensions of
the individual orbits to the ambient groups. The extension condition
includes the centralizer measures and unipotent Jacobian. Choose an
ambient parameter \(\delta\) and a scalar \(c\in\mathbb C^\times\).

* A bijection \(e\) identifies the extended source list with the ambient
  source list at \(\delta\) up to `SameOrbit`. The two lists of normalized
  coefficients must be nonzero factors for bifactors over the given local
  field. `RestrictionFactors` requires the root and pairing comparisons of
  [LeviBifactor](../SimultaneousTransfer/LeviBifactor.md) along \(e\).
  If the source list is nonempty, at one index the Levi coefficient must
  equal \(c\) times the corresponding ambient coefficient.
* A bijection \(t\) identifies the **pairs** of extended target classes
  with the pairs of ambient classes at \(\delta\), up to `SameOrbit` in
  each factor. The product of the two Levi coefficients at each pair
  must equal \(c\) times the product at its image. There is no requirement
  that \(t\) split into two bijections.

Under `LeviBifactorStatement`, these data imply `MeasuredDescent`.
The comparison uses the same scalar on source and target. Constructing
the class identifications, checking the centralizer measures and
establishing the normalization at a base pair remain geometric inputs.
