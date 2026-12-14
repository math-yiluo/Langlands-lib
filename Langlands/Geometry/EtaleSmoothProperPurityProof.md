# Smooth proper purity for lisse reduction systems

`smoothProperLisseSystemPurity` proves `SmoothProperLisseSystemPurityStatement`,
the inverse-limit formulation of Deligne, *La conjecture de Weil. II*,
Corollary 3.3.6, p. 206. Let \(q=|k|\) and let the lisse reduction system
have pointwise weight \(w\). In degree \(i\), take the inverse limit of
étale cohomology on the geometric fibre, extend scalars to the fraction
field \(K\), and then to \(\mathbb C\) along any embedding of \(K\).
For each \(j>0\), every eigenvalue of the operator induced by the lift of
the \(j\)-th power of model Frobenius is a Weil number of weight \(i+w\)
for \(q^j\).

## Proof

The theorem applies [`smoothProperPurityReduction`](EtaleSmoothProperPurityReduction.md)
to seven results. The reduction uses them as follows.

1. `coefficientPresentationExistence` presents the coefficients inside
   \(\overline{\mathbb Q}_\ell\), where \(\ell\) is the residue characteristic.
   `lambdaAdicComparison` supplies the cohomology and stalk comparisons
   and finite-dimensionality over \(K\). `lambdaAdicWeilSheaf` gives a
   lisse Weil sheaf with compatible Frobenius actions on closed-point
   stalks and on cohomology.
2. `geometricFibreIndependence` conjugates the local and cohomological
   operators when passing from the given geometric fibre to the one over
   `AlgebraicClosure k`. The local conjugacy preserves the pointwise
   hypothesis. By `pointwisePurityTransport` the Weil sheaf is punctually
   pure of weight \(w\) for every complex embedding of
   \(\overline{\mathbb Q}_\ell\).
3. `smoothLisseWeilSheafPurity` gives weight \(i+w\) on the Weil sheaf's
   degree \(i\) cohomology. It handles varying relative dimension by
   splitting off open and closed loci of maximal relative dimension and
   applying `WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse` on pieces
   of fixed relative dimension.
4. Extend the chosen embedding of \(K\) to an embedding \(\iota'\) of
   \(\overline{\mathbb Q}_\ell\). By finite-dimensionality and the
   Frobenius conjugacies, each eigenvalue in the statement has the form
   \(\iota'(\alpha^j)\) for an eigenvalue \(\alpha\) of Weil sheaf
   Frobenius. The absolute value of \(\alpha\) under every complex
   embedding is \(q^{(i+w)/2}\). `pureEigenvalueWeilNumber` turns this
   equality into algebraicity and the required Weil number
   property for the power.
