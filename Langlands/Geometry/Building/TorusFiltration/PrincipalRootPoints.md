# Principal roots of positive-depth torus points

Let \(K\) be `inertiaFixedField F`, the maximal unramified extension of
the non-archimedean local field \(F\) inside \(\Omega\), the separable
closure of \(F\). Write \(v\) for `sepClosureValuation F`, \(A\) for its
valuation ring `sepClosureIntegers F`, and \(\nu\) for the normalized
additive valuation `algebraicExtensionAddValuation F Ω`.

For a torus \(T\) over \(K\) and \(r > 0\), the subgroup
`localGeometricCharacterCongruence F T r` of \(T(K)\) consists of the
points \(t\) with \(\nu(\chi(t) - 1) \ge r\) for every character
\(\chi\) of \(T_\Omega\).

## Statements

- `principal_mul`: if \(v(a-1) < 1\) and \(v(b-1) < 1\) in \(\Omega\),
  then \(v(ab-1) < 1\). This follows from
  \(ab - 1 = a(b-1) + (a-1)\), \(v(a) = 1\) and the ultrametric
  inequality.
- `principal_galois`: an automorphism \(\sigma\) of \(\Omega\) over
  \(K\) preserves the condition \(v(a-1) < 1\), because \(v\) is
  invariant under \(\operatorname{Gal}(\Omega/F)\)
  (`Kottwitz.CompositumUniformizer.sepClosureValuation_map`).
- `exists_pow_eq_of_mem_localGeometricCharacterCongruence`: let \(T\)
  be a torus over \(K\), \(r > 0\), and \(d\) a natural number that is a
  unit of \(A\). Every \(t\) in `localGeometricCharacterCongruence F T r`
  is \(y^d\) for some \(y\) in the same subgroup.

## Proof of the root statement

The base change \(T_\Omega\) is split, since \(T\) splits over the
finite Galois field `(localTorusSplittingData F T hT).L` and splitting
persists to \(\Omega\). Also \(\Omega/K\) is Galois
(`IsGalois.tower_top_of_isGalois`).

1. For each character \(\chi\) of \(T_\Omega\), let
   \(z_\chi = \chi(t) \in \Omega^\times\). Since \(t\) lies in the
   congruence subgroup and \(r > 0\), \(v(z_\chi - 1) < 1\)
   (`geometricValue_pos_iff`).
2. `exists_principal_root` gives \(c_\chi \in \Omega\) with
   \(c_\chi^d = z_\chi\) and \(v(c_\chi - 1) = v(z_\chi - 1)\).
3. The map \(\chi \mapsto c_\chi\) is a homomorphism from the character
   lattice to \(\Omega^\times\). Indeed \(z_{\chi+\psi} = z_\chi z_\psi\)
   (`rationalCharacterEval_add`). Both \(c_{\chi+\psi}\) and
   \(c_\chi c_\psi\) are principal \(d\)-th roots of it (`principal_mul`),
   so they agree by uniqueness (`eq_of_principal_pow_eq`).
4. The map is Galois-equivariant. Since \(t\) is a \(K\)-point,
   \(z_{\sigma\chi} = \sigma(z_\chi)\)
   (`rationalCharacterEval_baseChangedCharacter` and
   `characterValue_galoisRepresentation_rationalBaseChangePoint`). Both
   \(c_{\sigma\chi}\) and \(\sigma(c_\chi)\) are principal \(d\)-th
   roots of it (`principal_galois`), so they agree.
5. Galois descent of character values,
   `exists_rationalPoint_characterValue_eq_of_equivariant`, gives
   \(y \in T(K)\) with \(\chi(y) = c_\chi\) for every \(\chi\).
6. \(y\) lies in the congruence subgroup, because
   \(\nu(c_\chi - 1) = \nu(z_\chi - 1) \ge r\).
7. \(y^d = t\). Rational points of \(T\) embed into those of
   \(T_\Omega\) (`rationalExtend_injective_of_isAffine`), and characters
   separate the points of the split torus \(T_\Omega\)
   (`eq_one_of_rationalCharacters_of_isSplitTorus`). Finally
   \(\chi(y^d t^{-1}) = c_\chi^d z_\chi^{-1} = 1\).

This root extraction is the step of Kaletha–Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), Appendix B.6, where positive-depth points of a
torus are written as \([L:K]\)-th powers. There \([L:K]\) is prime to
the residue characteristic, so \(d\)-th powers are bijective on
principal units.
