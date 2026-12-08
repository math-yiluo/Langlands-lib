# Flat families of the principal series of GL_r(ℂ)

A *flat family* for \(k\in\mathbb Z^r\) (`IsKPComplexFlatFamily k F`, defined in
`KPComplexJacquetFunctionalEquationStatement`) is a map \(s\mapsto F_s\) from
\(\mathbb C^r\) into functions on \(\mathrm{GL}_r(\mathbb C)\). Each \(F_s\) lies in the
smooth principal series of the characters \(\chi_i(z)=(z/|z|)^{k_i}|z|_{\mathbb C}^{s_i}\).
The restriction of \(F_s\) to \(U(r)\) does not depend on \(s\). These are the sections
\(f_t\) of Kazhdan and Patterson, *Metaplectic forms*, §I.2, used in §I.6.

The module proves:

- A function of the principal series is determined by its restriction to \(U(r)\)
  (`eq_of_eqOn_unitaryGroup`). The reason is the Iwasawa decomposition
  \(G=BU(r)\); the Library proves it as `ComplexPrincipalSeriesExtension.eq_of_eqOn_unitary`.
  Hence two flat families with one common member are equal
  (`IsKPComplexFlatFamily.eq_of_apply_eq`).
- On \(B\cap U(r)\), i.e. the diagonal phase matrices, the character of the principal series
  depends on \(k\) only, not on \(s\) (`principalSeriesCharacter_phase`). This follows from
  \(\chi_i(z)=\chi_i(z/|z|)\,|z|^{2s_i}\) (`kpComplexCharacterFamily_eq_phase`).
- The flat extension: let \(f\) be a \(U(r)\)-finite function of the principal series of
  \((k,s_0)\). Then `kpComplexFlatExtension f s` applies the explicit extension
  `ComplexPrincipalSeriesExtension.extension` to the restriction of \(f\) to \(U(r)\), with the
  characters of \((k,s)\). The result is a flat family (`isKPComplexFlatFamily_flatExtension`)
  whose members are all \(U(r)\)-finite (`kpComplexFlatExtension_mem`). Its member at \(s_0\)
  is \(f\) (`kpComplexFlatExtension_apply_self`), and on \(U(r)\) it equals \(f\)
  (`kpComplexFlatExtension_unitary`).
- If one member of a flat family is \(U(r)\)-finite, then every member is
  (`SimpleLineFamily.mem_kFinite`): `SimpleLineFamily.eq_lineFamily` expresses the other members as twists of the given member.
- The flat families for \(k\) form a complex subspace `kpComplexFlatFamilies k`.

The module also has small facts about `Unitary.toUnits` and membership in `unitaryCompact`
(`toUnits_mem_unitaryCompact`, `eq_toUnits_of_mem_unitaryCompact`), and the finite
dimensionality of the span of the right translates of the restriction of a \(U(r)\)-finite
function (`finiteDimensional_restriction_translates`).
