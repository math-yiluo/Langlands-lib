# The canonical map from étale to ordinary classical cohomology

For the classical morphism of sites \(\epsilon\), the unit
\(F\to\epsilon_*\epsilon^*F\) induces `sectionsComparison` by applying
étale sections and identifying sections of a direct image with
ordinary classical sections. This uses the given `adjunction` and the
terminal-object section isomorphism `directImageSectionsIso`.

Since \(\epsilon^*\) is exact, it acts on bounded-below complexes and
preserves quasi-isomorphisms. `derivedComparison` uses the universal
property of right derivation on the termwise sections comparison.
Taking a coefficient sheaf in degree zero gives
`derivedSectionsComparison`. The right-derived comparison
`cohomologyComparison` applies `ExactBaseChange.baseChangeNatTrans`
to the same map of section functors.

This is the canonical map of SGA 4, Tome 3, Exposé XI, Théorème
4.4(iii), printed pp. 74–75 (PDF pp. 77–78,
`sga4-1973-tome3-deligne-xvii-original-scan`). The construction makes sense
for all étale module coefficients on a complex scheme locally of finite
type. The theorem asserts invertibility in the finite locally constant
case under its geometric hypotheses.
