# Character data of the exceptional principal series over \(\mathbb C\)

This module prepares the data used in the complex case of parts (c) of Theorems I.6.4 and I.6.5
of Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHÉS 59, 1984), as stated in
`KPComplexExceptionalWhittakerStatement`. It works in the namespace
`Langlands.KazhdanPatterson.ComplexExceptional`.

**Character data.** For a continuous character \(\eta\) of \(\mathbb C^\times\),
`characterData η hη` is a `ComplexCharacterData` whose character is \(\eta\); its weight \(w\in\mathbb Z\)
and exponent \(e\in\mathbb C\) are chosen by `exists_complexCharacterParameters`, so that
\(\eta(z)=(z/|z|)^{w}\,|z|^{2e}\). For characters \(\chi_0,\dots,\chi_m\),
`exceptionalData m χ hχ` is the list of the data of \(\chi_0,\dots,\chi_m\), of length \(m+1\)
(`length_exceptionalData`), and `exponent m χ hχ i` is the exponent \(e_i\) at position \(i\)
(`characterData_exponent` identifies it with the exponent of `characterData (χ i) (hχ i)`).

**Position characters and principal series.** `ComplexPermutation.complexPositionCharacter_eq_get` and
`complexPositionExponent_of_lt` read the position character and exponent of a list at an index
inside the list. Hence the position characters of `exceptionalData m χ hχ` are the \(\chi_i\) and
those of its reverse are the \(\chi_{m-i}\), for \(i\le m\)
(`complexPositionCharacter_exceptionalData`, `complexPositionCharacter_exceptionalData_reverse`).
The principal series `principalSeries F N χ` depends only on the first \(N\) characters
(`principalSeriesCharacter_congr`, `principalSeries_congr`). Therefore the principal series of
\(\chi\) and of \(i\mapsto\chi_{m-i}\) on \(\mathrm{GL}_{m+1}(\mathbb C)\) are the standard modules
`complexStandardModule (m + 1)` of `exceptionalData m χ hχ` and of its reverse
(`principalSeries_eq_exceptionalData`, `principalSeries_reverse_eq_exceptionalData`).

**Exponents under the exceptional condition.** The position characters have the phase-power form
with exponents \(e_i\) (`isPhasePower_exceptionalData`), so \(|\chi_i(z)|=|z|^{2\operatorname{Re}e_i}\)
(`norm_character`). Suppose \(0<n\) and `IsKPComplexExceptional m n` holds, that is
\((\chi_i(z)/\chi_{i+1}(z))^n=|z|^2\) for \(i<m\) and \(z\in\mathbb C^\times\), where \(|z|^2\) is the
normalized absolute value of \(\mathbb C\). Evaluating the norms at \(z=2\) gives
\(2^{2n(\operatorname{Re}e_i-\operatorname{Re}e_{i+1})}=4\), hence
\(\operatorname{Re}e_i-\operatorname{Re}e_{i+1}=1/n\) (`exponent_re_sub_succ`). By induction
\(\operatorname{Re}e_i=\operatorname{Re}e_0-i/n\) (`exponent_re_eq`), so
\(\operatorname{Re}e_i-\operatorname{Re}e_j=(j-i)/n\) for \(i,j\le m\) (`exponent_re_sub`).
Consequences:

- the exponents strictly decrease in real part, `IsStrictlyDominant (exponent m χ hχ) m`
  (`isStrictlyDominant_exponent`);
- the list is in Langlands order, `IsComplexLanglandsOrdered` (`isComplexLanglandsOrdered_exceptionalData`);
- if \(m+1\le n\), no two entries are linked, `IsComplexUnlinked`
  (`isComplexUnlinked_exceptionalData`). If entries \(i<j\) were linked by integers \(p,q\) with
  \(pq>0\), adding the two linking equations gives \(p+q=2(e_i-e_j)\), whose real part is
  \(2(j-i)/n\). Since \(0<j-i\le m<n\), this lies strictly between \(0\) and \(2\), so \(p+q=1\);
  this contradicts \(pq>0\), which forces \(p\) and \(q\) to have the same sign.

**Haar measures.** `exists_eq_smul_entryHaar` shows that every Haar measure \(\mu\) on the upper
unipotent group of \(\mathrm{GL}_{m+1}(\mathbb C)\), with its Borel structure, equals
\(c\cdot\) `entryHaar ν (m + 1)` for some real \(c>0\), where `entryHaar ν` is the entry-product Haar
measure of an additive Haar measure \(\nu\) on \(\mathbb C\). The upper unipotent group is locally
compact and second countable through its closed embedding `upperEntryCoordinates` into the entry
coordinates, and the constant is Mathlib's `Measure.haarScalarFactor`, positive by
`Measure.haarScalarFactor_pos_of_isHaarMeasure`; uniqueness is `Measure.isMulLeftInvariant_eq_smul`.
