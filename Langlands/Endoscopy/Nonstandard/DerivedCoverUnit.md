# One rank bound for the nonstandard pairs of §4.11

Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*,
§4.11(d),(f), p. 52, uses §4.10 for the triple
\((H_{\epsilon,\mathrm{SC}},\bar H_{\mathrm{SC}},j_*)\).
`DerivedCoverUnitStatement` isolates a uniform consequence of
[`NonstandardUnitStatement`](UnitTransfer.md) for all the pairs that occur
this way. Its geometric hypotheses on the first group also apply to other
closed subgroups.

Fix \(n\). There is a bound \(N\) for all the following data over
nonarchimedean local fields \(F\) of characteristic zero with residue
characteristic \(p>N\).

* The ambient affine group \(H\) has split rank at most \(n\) over the
  algebraic closure \(K\) of \(F\).
* The map \(i:C\to H\) exhibits a closed subgroup. The maps
  \(A\xrightarrow{\pi}D\xrightarrow{d}C\) exhibit \(D\) as the derived
  group of the connected reductive group \(C\) and \(A\) as the simply
  connected cover of \(D\).
* `T : Triple A B` supplies the nonstandard correspondence. Each root
  scale is positive, and neither its numerator nor its denominator is
  divisible by \(p\). Each group of the pair has a reductive integral
  model over the valuation ring.

For ambient Haar measures of hyperspecial mass one and the two
hyperspecial Lie lattice indicators, the first test transfers to the
second. The conclusion is `LeviTriple.Matches`, including matched
stabilizer measures, convergence and equality of unnormalized stable
orbital integrals.

In §4.11 take \(C=H_\epsilon\), the connected centralizer, and
\(B=\bar H_{\mathrm{SC}}\). Condition (d) includes the two hypotheses of
§4.10 on the unramified groups and the scales. Given these data, one can
bound both character ranks using the ambient absolute rank alone. The
cover maps into \(H\) by a finite homomorphism, and the rational character
spaces of the two members of the triple are isomorphic. This explains the
uniformity in \(\epsilon\), the barred datum and the scales, without
imposing a bound on ramification. The statement takes the subgroup, the
cover, the triple and the integral models as inputs. Constructing them in
group descent is a separate step.
