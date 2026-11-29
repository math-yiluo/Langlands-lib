# Supercuspidality from compactly supported determinant-unit coefficients

This module proves the converse direction of Harish-Chandra's criterion for
\(G = GL_n(F)\), where \(F\) is a nonarchimedean local field and \(n > 0\). The
statement is phrased on \(G\) itself rather than on a Levi subgroup.

## Statement

`Langlands.GeneralLinear.isSupercuspidal_of_compactDeterminantUnitCoefficients`:
let \(\rho\) be an admissible complex representation of `GeneralLinear n F` with
\(n > 0\). Let \(G^\circ\) be the subgroup of \(g\) with \(|\det g| = 1\), the kernel
of `(LocalFieldData.ofInstances F).determinantNorm n`, with the subspace topology.
Suppose that for every vector \(v\) and every linear functional \(\ell\) that is a
smooth vector of the algebraic dual `ρ.dual`, the coefficient
\(g \mapsto \ell(\rho(g) v)\) on \(G^\circ\) has compact support. Then \(\rho\) is
supercuspidal (`IsSupercuspidal ρ`).

The theorem asks for compact support only of coefficients against functionals that
are smooth for the whole group \(G\).
Since \(G^\circ\) is open in \(G\), a functional is smooth for the restriction of
\(\rho\) to \(G^\circ\) exactly when it is smooth for \(\rho\)
(`isSmoothVector_restrict_open_iff`). So this hypothesis is the same as condition
(4) of Bernstein–Zelevinsky's Theorem 3.21, which is stated with the smooth dual of
the restricted representation.

## Proof

The proof passes to the one-block Levi subgroup
`CuspidalSupport.LeviAdmissibility.oneBlock n hn`, written \(M\). Its Levi
embedding \(M \to G\) is evaluation at the single block (the private lemma
`oneBlock_leviEmbedding_eval`, a copy of the private lemma
`oneBlock_embedding_eval` of the module
`Langlands.AllField.Representation.GodementJacquet.SupercuspidalCoefficientTests`), and it is a continuous group isomorphism
(`BlockShape.singleBlockLeviEquivContinuous`). Put \(\rho_M = \rho \circ (M \to G)\).

1. *Admissibility.* \(\rho_M\) is admissible because \(\rho\) is
   (`isAdmissible_comp_continuousMulEquiv_iff`).
2. *Compact coefficients on \(M^\circ\).* Take a vector \(v\) and a functional
   \(\ell\) smooth for the restriction of \(\rho_M\) to the determinant-unit
   subgroup \(M^\circ\)
   (`AllField.CuspidalSupport.determinantUnitRestriction`). This subgroup is open,
   so \(\ell\) is smooth for \(\rho_M\) (`dual_comp_monoidHom`,
   `isSmoothVector_restrict_open_iff`), and hence for \(\rho\)
   (`isSmoothVector_dual_comp_continuousMulEquiv_iff`). The hypothesis gives
   compact support of the coefficient on \(G^\circ\). The homeomorphism
   `AllField.GodementJacquet.oneBlockDeterminantUnitHomeomorph` identifies
   \(G^\circ\) with \(M^\circ\) and carries this coefficient to the
   coefficient of \(\rho_M\). Thus \(\rho_M\) satisfies
   `HasCompactSmoothDualCoefficients` on \(M^\circ\).
3. *Quasicuspidality.* The Levi form of the converse Harish-Chandra theorem,
   `AllField.CuspidalSupport.leviHarishChandraConverseTheorem`, applied to the
   smooth representation \(\rho_M\), gives `IsLeviQuasicuspidal`.
4. *Supercuspidality.* For a single block, admissibility and quasicuspidality of
   \(\rho_M\) together are equivalent to supercuspidality of \(\rho\)
   (`AllField.CuspidalSupport.singleBlockCuspidalityClause`).

## Source

I. N. Bernshtein and A. V. Zelevinskii, *Representations of the group GL(n,F)
where F is a non-Archimedean local field*, Russian Mathematical Surveys **31**:3
(1976), 1–68 (BZ76), Theorem 3.21, implication (4) ⇒ (1) (§§3.20–3.21, printed pp. 34–35).
The Library's statement of this implication for Levi subgroups, and its comparison
with the source, are in `Langlands.Representation.CuspidalSupport.HarishChandraConverseStatement`.
Literature ID `bernstein-zelevinsky-1976-representations-gln`.
