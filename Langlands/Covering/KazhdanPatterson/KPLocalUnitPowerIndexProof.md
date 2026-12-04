# Exact indices of local unit powers

The theorem `kpLocalUnitPowerIndex` proves `KPLocalUnitPowerIndexStatement`
at every universe level. Let \(F\) be a nonarchimedean local field with
valuation ring \(\mathcal O\), maximal ideal \(\mathfrak m\), residue field of
order \(q\), and let \(n\) be a natural number that is nonzero in \(F\).
Write \(m=|\mu_n(F)|\). The theorem proves that the \(n\)-th powers have
finite index in \(\mathcal O^\times\) and in \(F^\times\), and that
\[
 [\mathcal O^\times:(\mathcal O^\times)^n]=\frac{m}{|n|_F},\qquad
 [F^\times:(F^\times)^n]=\frac{nm}{|n|_F},
\]
with \(|\cdot|_F\) the residue-normalized absolute value
`LocalField.residueNormalizedAbsoluteValue`.

## Proof

Kazhdan and Patterson prove the first formula by comparing Haar measures
through the Jacobian of \(x\mapsto x^n\). The Lean proof instead counts
cosets of congruence subgroups.

Let \(k\ge 0\) be the normalized order of \(n\), so that \(|n|_F=q^{-k}\),
and let \(\varpi\) be the Library's uniformizer `LocalField.uniformizer F`.
Put \(A=1+n\varpi\mathcal O\) and \(B=1+n^2\varpi\mathcal O\), as subgroups
`integerCongruenceUnits` of \(\mathcal O^\times\), and let \(f\) be the
\(n\)-th power map on \(\mathcal O^\times\).

1. **\(f(A)=B\).** Write \(n=e+1\). The binomial expansion
   `one_add_mul_mul_pow_eq` gives
   \((1+n\varpi z)^n=1+n^2\varpi\,(z+\varpi z^2S)\) for an element
   \(S\in\mathcal O\), so \(f(A)\subseteq B\). Conversely, \(\mathcal O\)
   is \(\mathfrak m\)-adically complete (`isAdicComplete_integer`). For
   each \(w\in B\), the Hensel lemma `exists_one_add_mul_mul_pow_eq` with
   \(c=\varpi\) gives \(z\in\mathcal O\) such that the element
   \(x=1+n\varpi z\) satisfies \(x^n=w\). Since \(w\) is a unit, so is
   \(x\) (`isUnit_pow_iff`), and \(x\equiv1\) modulo \(n\varpi\) places
   it in \(A\). Hence \(B\subseteq f(A)\).
2. **\(f\) is injective on \(A\).** If \((1+n\varpi z)^n=1\), the same
   expansion and \(n^2\varpi\neq0\) give \(z(1+\varpi zS)=0\). The second
   factor is one plus an element of \(\mathfrak m\), hence nonzero, so
   \(z=0\). Thus \(A\cap\ker f\) is trivial.
3. **The index of the image.** Mathlib's `Subgroup.index_map` gives
   \([\mathcal O^\times:B]=[\mathcal O^\times:A\ker f]\,[\mathcal O^\times:f(\mathcal O^\times)]\),
   and \([A\ker f:A]=|\ker f|\) because \(A\cap\ker f\) is trivial. With
   \([\mathcal O^\times:B]=[A:B]\,[A\ker f:A]\,[\mathcal O^\times:A\ker f]\),
   cancelling the factor \([\mathcal O^\times:A\ker f]\), which is nonzero
   because \(B\) has finite index (`integerCongruenceUnits_finiteIndex`),
   yields \([\mathcal O^\times:f(\mathcal O^\times)]=[A:B]\,|\ker f|\).
4. **The kernel.** Every \(n\)-th root of unity of \(F\) has valuation one,
   so it is a unit of \(\mathcal O\). The inclusion of
   \(\mathcal O^\times\) in \(F^\times\) therefore identifies \(\ker f\)
   with `rootsOfUnity n F`, and \(|\ker f|=m\).
5. **The relative index.** An element of \(\mathcal O\) of normalized
   order \(j\) generates the ideal of elements of order at least \(j\). The
   inclusion in \(F^\times\) therefore maps \(A\) and \(B\) onto the layers
   \(U^{k+1}\) and \(U^{2k+1}\) of the unit filtration
   `FML.unitFiltration`. The index formula `FML.relIndex_unitFiltration`
   (\([U^a:U^b]=q^{b-a}\) for \(1\le a\le b\)) gives \([A:B]=q^k\).
   Hence \([\mathcal O^\times:(\mathcal O^\times)^n]=q^k m=m/|n|_F\), and
   the image has finite index because it contains \(B\).
6. **Field units.** By `LocalField.uniformizerUnitDecomposition`,
   \((u,j)\mapsto u\varpi^j\) is an isomorphism
   \(\mathcal O^\times\times\mathbb Z\to F^\times\). It carries the product
   of the two \(n\)-th power subgroups onto \((F^\times)^n\). The subgroup
   \(n\mathbb Z\) has index \(n\) in \(\mathbb Z\)
   (`Int.index_zmultiples`), and `Subgroup.index_prod` gives
   \([F^\times:(F^\times)^n]=n\,[\mathcal O^\times:(\mathcal O^\times)^n]=nm/|n|_F\).
   Finite index in \(F^\times\) is
   `GaloisCohomology.Local.finiteIndex_range_powMonoidHom`.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), Lemma 0.3.2, p. 56 (PDF p. 23). The source writes \(n'\) for
\(|\mu_n(F)|\) and derives the second formula from the first.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
