# The unramified line in a genuine principal series: proof

`Langlands.KazhdanPatterson.kpUnramifiedPrincipalSeries` proves
`Langlands.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement` at universe `u`. This is
the canonical-extension paragraph of Kazhdan–Patterson §I.1 together with Lemma I.1.3. Let
\(F\) contain a primitive \(n\)-th root of unity with \(|n|_F=1\), and let \(r>0\). Take the
parameter-\(c\) cover with the normalized integral splitting, and let \(\omega\) be an
unramified, normalized genuine central character. Then:

- there is exactly one canonical tame inducing datum with central character \(\omega\);
- for every inducing datum with central character \(\omega\), the \(K^*\)-fixed vectors of
  its normalized principal series form a line;
- for the canonical datum, exactly one of those vectors has scalar value \(1\) at the
  identity.

## Proof

The statement supplies the diagonal formula `hσ`. The Hilbert symbol facts come from the
Library:

- skew symmetry of \(H\), from `KTheory.hilbertNormResidue_mul_swap`;
- left radical of \(H\) equal to \((F^\times)^n\), from the injectivity on the unit power
  quotient in `KTheory.hilbertNormResidue_localLaws`.

Both hold for either convention \(H=(\,,\,)\) or \(H=(\,,\,)^{-1}\) (private lemma
`hilbertPairing_skew_and_radical`). The condition \(|n|_F=1\) makes \(n\) an integral unit,
so its image in the residue field is nonzero (private lemma `residue_natCast_ne_zero`, via
`Langlands.Plancherel.fieldNormUnits_ker`).

Then:

1. `isMaximalCommutative_kpTameInducingSubgroup` shows that the tame inducing subgroup is
   maximal commutative.
2. `existsUnique_isCanonicalTame` gives the unique canonical tame datum \(P_0\) with
   central character \(\omega\), which is the first conclusion.
3. For any \(P\) with central character \(\omega\),
   `KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one` applied to
   \(P_0\) and \(P\) gives the one-dimensional fixed line.
4. For canonical \(P\), `KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one` gives
   the unique normalized vector.

The modules `KPTameCanonicalExtension`, `KPIntegralIwasawa` and `KPUnramifiedSphericalLine`
contain these steps. Their pages describe the arguments.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.1,
pp. 59–60 (PDF pp. 26–27), the canonical-extension paragraph and Lemma I.1.3.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
