# Unitarizable socles of descending lines of a cuspidal representation

Let \(\rho\) be an irreducible quasicuspidal genuine representation of the Kazhdan–Patterson
cover of \(\mathrm{GL}_r\), \(r > 0\), in the covered family `KPFamilyRep` with the
Hilbert-symbol comparison (`kpHilbertFamilyBlockMapData`). Write \(\rho\nu^x\) for its real
determinant twist `kpLineTwist x ρ`. This module shows that a descending line
\(\rho\nu^{b_0}, \rho\nu^{b_0 - t}, \dots, \rho\nu^{b_0 - (m-1)t}\) with reducible adjacent pairs
and suitably centered exponents is the uniform Jacquet module of an irreducible unitarizable
genuine representation.

## Elementary lemmas

- `perm_eq_one_of_adjacent_lt`: a permutation \(e\) of `Fin m` with
  \(e^{-1}(p) < e^{-1}(p+1)\) for every consecutive pair is the identity.
- `sum_range_descendingLine`: \(\sum_{i < j} (b - ti - c) = j(b - c) - t\,j(j-1)/2\).
- `sum_filter_val_lt_eq_sum_range`: a sum over the first \(j \le m\) elements of `Fin m` equals
  the sum over `range j`.
- `sum_range_descendingLine_pos`: if \(t > 0\) and \(\sum_{i < m} (b - ti - c) = 0\), then every
  sum over a prefix of length \(0 < j < m\) is positive. The prefix averages decrease in \(j\).

## Central scalars on a twist

- `kpLineTwist_coverScalarPower`: if the \(n\)-th power of a lifted scalar \(a\)
  (`coverScalarPower`) acts on \(\rho\) by \(z_0\), it acts on \(\rho\nu^y\) by
  \(\lvert a^{nr}\rvert^y z_0\).
- `kpLineTwist_coverScalarPower_centeredNorm`: if \(\rho\) has a central character \(\chi_0\) of
  norm \(\lvert\det\rvert^{-c_0}\), then the \(n\)-th power of the lifted uniformizer \(\varpi\) acts
  on \(\rho\nu^y\) by the value of `kpLineTwistCentralCharacter y χ₀`, of norm
  \(\lvert\varpi^{nr}\rvert^{y - c_0}\).

## The unitarizable socle of a descending line

`exists_unitarizable_descendingLine_block` assumes the following:

- \(\rho\) has a central character \(\chi_0\) of norm \(\lvert\det\rvert^{-c_0}\);
- \(t > 0\), and some metaplectic tensor product of \((\rho, \rho\nu^t)\) on the shape \((r, r)\)
  has reducible normalized induction (`HasReducibleTensorInduction`);
- \(m > 0\) and \(\sum_{i < m} (b_0 - ti - c_0) = 0\).

It produces an irreducible, admissible, unitarizable genuine representation \(\pi\) of the cover
of \(\mathrm{GL}_{mr}\) and a character \(\omega\). The normalized Jacquet module of \(\pi\) along
the uniform shape with \(m\) blocks of size \(r\) is a metaplectic tensor product, with ambient
central character \(\omega\), of the line \(\lambda_i = \rho\nu^{b_0 - ti}\).

The proof has the following steps.

1. **The tensor.** `exists_isGenuineMetaplecticTensorProduct_some_centralCharacter` gives a
   metaplectic tensor product \(\tau\) of the \(\lambda_i\). Its ambient central character is
   unitary because the weighted exponent sum vanishes
   (`IsGenuineMetaplecticTensorProduct.norm_character_eq_one_of_weighted_sum_eq_zero`).
2. **Regularity and the socle.** The \(n\)-th power of the lifted uniformizer acts on block
   \(i\) of \(\tau\) by a scalar \(z_i\) of norm \(\lvert\varpi^{nr}\rvert^{b_0 - ti - c_0}\). These
   norms are pairwise distinct. The transport \(A\) of \(\tau\) to the root-subset Levi is
   irreducible and cuspidal (`isKPStandardCuspidal_pullback_of_tensor'`), and its central
   character is regular (`isKPUniformRegularCharacter_of_blockScalarPower_of_isIrreducible`).
   So `kpUniformInduction_isIrreducibleSocle_of_regular` gives finite length and an
   irreducible socle \(V\) of the induction of \(A\).
3. **Adjacent reducibility.** For each \(p\), the pair \((\lambda_p, \lambda_{p+1})\) is a twist
   of \((\rho\nu^t, \rho)\) and has reducible induction (`hasReducibleTensorInduction_descending`,
   `HasReducibleTensorInduction.uniformTwo_of_twoBlocks`). Hence the relative induction of \(A\)
   to the Levi merging blocks \(p, p+1\) is reducible
   (`not_isIrreducible_kpLeviInduction_adjacentMerge`).
4. **The profile.** By `HasKPUniformProfile.adjacent_lt_of_not_isIrreducible`, every Jacquet
   profile \(e\) of \(V\) has \(e^{-1}(p) < e^{-1}(p+1)\), so \(e = 1\) by
   `perm_eq_one_of_adjacent_lt`.
5. **Unitarizability.** For the identity profile, the product of the norms \(\lvert z_i\rvert\)
   over a proper prefix is \(\lvert\varpi^{nr}\rvert\) raised to a positive prefix sum, hence below
   one (`sum_range_descendingLine_pos`). The covered Casselman criterion
   `exists_isUnitarizable_of_profileNorms_of_standardCuspidal` gives an irreducible, admissible,
   unitarizable genuine \(\pi\) whose transport to the Levi of the full root set is isomorphic to
   \(V\).
6. **The Jacquet module.** With \(a = \varpi^{-1}\), the \(n\)-th power of the lifted scalar acts
   on \(\lambda_j\) by \(\alpha\beta^j\), with \(\alpha = \lvert\varpi^{-nr}\rvert^{b_0} z_1 \neq 0\),
   \(z_1\) its scalar on \(\rho\) (`exists_coverScalarPower_scalar`), and
   \(\beta = \lvert\varpi^{-nr}\rvert^{-t} \in (0, 1)\).
   `uniformSocle_normalizedJacquet_equiv_of_geometric_levi` (module `KPGeometricSocleJacquet`)
   identifies the Jacquet module of \(\pi\) with \(\tau\), and
   `IsGenuineMetaplecticTensorProduct.of_iso` transfers the tensor property.

The theorem supplies the two factors in the integer case of the proof of Lapid and Mínguez,
Appendix A, Lemma A.3 (manuscript pp. 46–47, display (A.1)). These are the socle of the segment
with labels \(k, \dots, 1\) and the socle of the pair with labels \(k + 1\) and \(0\), after
centering. Kaplan, Lapid and Zou, §7.1 (printed p. 1082), follow that proof for Kazhdan–Patterson
covers. The route through Casselman's criterion and the profile argument above is internal to
the Library.
