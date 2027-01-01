# The central character of the supplementary correction

James Arthur, *A stable trace formula III. Proof of the main theorems*,
§3, pp. 28–30 and 38–39, uses the full auxiliary character in (3.2′)
and writes the supplementary function as a compact modification minus
a correction in (3.9). Here is a criterion for the correction in
`LocalNormFormula` to belong to that character space when the compact
modification is given on the common regular rows `N.points`.

## Compact transfer

Write $T$ for transfer of compact orbital classes and $u_w$ for
translation on the source quotient, normalized by
$O_p(u_w x)=O_{wp}(x)$. For each auxiliary central lift $z$,
`MatchingLevi.MatchesCentre` requires a source central element $w$
such that for every common regular row $r$ and compact class $x$,
$$
 S_{zr}(Tx)=\widetilde\zeta'(z)^{-1}\zeta(w)\,S_r(Tu_w x).
$$
This is a compatibility condition on compact transfer. The quotient of
characters compensates for the factor $\zeta(w)^{-1}$ on a source
class with the prescribed character. `matchesCentre_of_coeff` proves
the condition when shifts preserve the common rows and there is a
bijection of the supports of the finite transfer rows carrying each
coefficient to its multiple by this quotient and each orbital
evaluation to the translated evaluation. The proof reindexes the
finite sum given by `dualMap_eval`, including the case of empty support.
The factor comparison and choice of bijections are inputs.

Let $\ell$ be a linear form on source distributions satisfying the
inverse character law on source evaluations regular in the ambient
group. `MatchesCentre.transferred` applies $\ell$ to the transposed
compact transfer identity. Every nonzero summand at $r$ is regular
in the ambient group by `MatchingLevi.regular`, so the character law
cancels $\zeta(w)$ term by term. This gives the desired inverse
auxiliary character even though $\ell$ need not be evaluation on a
single source test.

## Projected rows

For a fixed test in `G.zeroTests T`, take $\ell$ to be the projected
`weightedDefect C` evaluated on that test. `ordinaryValue_regularData`
derives its character law from compact rows for the two comparison
terms, their identified regular values and the ordinary compact
modification. Subtract the modified rows and remove their correction
with `CompactRow.uncorrected`.

The individual equations are those of Arthur, *A stable trace formula I.
General expansions*, §6, pp. 83–85, (6.1)–(6.4). For a nonprincipal
datum with matched lower rows, the comparison on a transferred argument
is the proper ambient sum minus the invariant term. Its negative is the
supplementary distribution. The full quasi-split endoscopic integral
also contains the supplementary term, so its difference with the
invariant integral vanishes there. In particular, the ordinary
comparison input above cannot be inferred just from the full
quasi-split identity.

`regularAt_transfer` uses `LocalizedLevi.supplementary_eq`,
`individualDifference_eq` and `heightTransfer` to express the regular
supplementary value as $-\ell(T^*S_r)$. The character law follows by
`regularAt_law`. For `theta_mem_of_transfer`, the lower placements
give admissibility, so the correction evaluates to the modified value
minus this supplementary value. The compact row supplies the shift
law for the first term. Density of the common rows gives separation,
which extends the difference law to every regular point. Finally the
finite comparison `H.HeightComparison D₀`, smoothness of the auxiliary character and
compactness of its central height fibres allow `mem_orbital_iff` to
produce membership in the full orbital image.
