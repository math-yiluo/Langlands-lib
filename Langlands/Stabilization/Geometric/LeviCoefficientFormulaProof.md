# Proof of the coefficient formulas of Proposition 10.3

The module `Langlands.Stabilization.Geometric.LeviCoefficientFormulaProof`
proves `LeviCoefficientFormulaStatement` as `leviCoefficientFormula`. This is
the passage from the two identities of forms to the coefficient formulas
(10.10) and (10.11) in the proof of Proposition 10.3 of J. Arthur, *A stable
trace formula I. General expansions*, Doc. Math. 7 (2002), §10,
pp. 137–141. The statement takes `EndoscopicLevelFormsStatement` as a
premise. The proof also uses the theorems `orbitalSeparation`,
`localization`, `transferRows`, `coefficientRecursion` and
`leviLevelComparison`, which prove `OrbitalSeparationStatement`,
`LocalizationStatement`, `TransferRowsStatement`,
`CoefficientRecursionStatement` and `LeviLevelComparisonStatement`.

## The test and the set of places

The theorem `leviCoefficientFormula` treats (10.10) and (10.11) separately.
For (10.10) fix $\gamma \in$ `L.ΓE`. `orbitalSeparation` uses orbital local
variation and the discreteness of `L.ΓE`, with the invariant bases `A.D.A`.
It gives a single test $f$ with $f_G(\gamma) = 1$ and $f_G(\gamma') = 0$ for
every other $\gamma' \in$ `L.ΓE`. For (10.11) fix a quasi-split $G$ and
$\delta \in$ `L.ΔE`, and use the extended endoscopic bases `A.D.B` and
`L.ΔE` in the same way.

The test is chosen before $S$. The largeness hypothesis of the statement,
applied to this $f$, gives `CoefficientInputs` for all sufficiently large
$S$, provided every place of $S \setminus V$ lies outside `Vram` and
`Vfund`. That condition holds because `Vram ∪ Vfund ⊆ A.V` (the local
lemma `good`). The threshold for $S$ therefore depends on the chosen
coordinate through $f$. At such an $S$, `endoscopic_at` and `stable_at`
below prove `EndoscopicFormulaAt` and `StableFormulaAt`.

## Reading a sum on the separating test

- `read_sum`: if $x \in E$ and $v$ is the indicator function of $x$ on $E$,
  then $\sum_{y \in E} c(y)\, v(y) = c(x)$.
- `read_block`: let $B$ be bases of the local spaces $U_p$, let $d$ be a
  family of blocks with finitely many nonzero members, and let $f$ take the
  value $1$ at the basis vector indexed by $x$ and $0$ at the other basis
  vectors indexed by a set $E$. If every index at which $d$ has a nonzero
  coordinate lies in $E$, then the block sum of $d$ at $f$ is the
  $x$-coordinate of $d$. The second part of `localization` expands the block
  sum as the finite sum of the summands (coordinate times value), and only
  the summand at $x$ survives.

## Constant terms and adjoint restrictions

`LeviInduction.endoscopic_constant`: for a proper Levi induction, an
element $\nu$ of the extended endoscopic basis of $M$ and a constant term
$g$ of $f$, the family `indΔ ν` has finitely many nonzero blocks, and its
block sum at $f$ is the endoscopic value of $g$ at $\nu$. By definition
`indΔ ν` is the sum of the induced families `indΓ μ` weighted by the
transfer row of $\nu$, over the finite support of that row. All its blocks
vanish outside the finite union $t$ of the supports of these `indΓ μ`, so
every block sum involved is a sum over $t$. The third part of
`transferRows` writes the endoscopic value of $g$ at $\nu$ as the sum of
the transfer coefficients times the invariant values of $g$. After
interchanging the two finite sums, `evaluates` identifies the block sum of
each `indΓ μ` at $f$ with the invariant value of $g$ at $\mu$.

Fix $S$, the Weyl orders and the data `H : CoefficientInputs` for the test
$f$, with constant terms `H.t j` on the proper Levi subgroups.

- `invariant_value`: if $f$ separates $\gamma$ in `L.ΓE` and
  $\mu \in$ `(L.levi j).M.C.ΓEell`, then the invariant value of `H.t j` at
  $\mu$ is `resΓ γ μ`. By `evaluates` this value is the block sum of
  `indΓ μ` at $f$. Every index $\gamma'$ with `resΓ γ' μ ≠ 0` lies in
  `L.ΓE` by the definition of `L.ΓE`. So `read_block` for the bases `A.D.A`
  gives the $\gamma$-coordinate, which is `resΓ γ μ`.
- `endoscopic_value`: in the same way, with `endoscopic_constant` and the
  bases `A.D.B`: if $f$ separates $\delta$ in `L.ΔE` and
  $\nu \in$ `(L.levi j).M.C.ΔEell`, the endoscopic value of `H.t j` at $\nu$
  is `resΔ δ ν`.

## The proper terms of (10.10)

`proper_endoscopic` proves that the form `endoscopicProper` on the constant
terms equals `properEndoscopicRow` at $\gamma$. Compare the two sums term by
term in the Levi index $j$ and in $\mu$. If the coefficient
`leviEndoscopicCoefficient` at $\mu$ vanishes, both terms vanish.
Otherwise some product $\mu \times k$ has a nonzero elliptic coefficient
`aEndEll`. By the last part of `coefficientRecursion`, applied to the
elliptic inputs of the level data on the Levi subgroup, $\mu \times k$
lies in the extended elliptic set on $S$. Then the hypothesis `subΓ` gives
$\mu \in$ `(L.levi j).M.C.ΓEell`, and `invariant_value` replaces the
invariant value of the constant term by `resΓ γ μ`.

## The proper terms of (10.11)

`stable_support`: suppose $G$ is quasi-split and the coefficient
`leviStableCoefficient` at $\nu$ is nonzero. Then
$\nu \in$ `(L.levi j).M.C.ΔEell`. If moreover the endoscopic value of
`H.t j` at $\nu$ is nonzero, then $\nu \in$ `(L.levi j).M.C.Δell`. Some
summand $b_{ell}(\nu \times \ell)\, s(\ell)$ is nonzero. By the last part
of `coefficientRecursion`, $\nu \times \ell$ lies in the extended elliptic
set on $S$, and `subΔ` gives the first assertion. If the endoscopic value
is nonzero as well, the largeness condition `StableLarge` of `GapData`
makes $\nu \times \ell$ admissible. The elliptic vanishing `smaller` on the
Levi subgroup then forces $\nu \times \ell$ to be stable, since its
coefficient is nonzero. The hypothesis `stable` gives that $\nu$ is stable.

`proper_stable` proves that the form `stableProper` on the constant terms
equals `properStableRow` at $\delta$. Compare the two sums term by term in
the Levi index $j$. If $\delta \in$ `L.Δ`, `OrbitalLevis.stableTerm` is the
sum of `resΔ δ ν` times the coefficient. For each $\nu$ with a nonzero
coefficient, `stable_support` gives $\nu \in$ `(L.levi j).M.C.ΔEell`, and
`endoscopic_value` replaces the endoscopic value by `resΔ δ ν`. If
$\delta \notin$ `L.Δ`, the term `OrbitalLevis.stableTerm` is $0$. A nonzero
summand of the form at some $\nu$ would give
$\nu \in$ `(L.levi j).M.C.Δell` by `stable_support`, and
`resΔ δ ν ≠ 0` by `endoscopic_value`. Then $\delta \in$ `L.Δ` by the
definition of `L.Δ`, a contradiction. So the proper part of the stable
form vanishes off the stable domain.

## Assembly

`endoscopic_at`: the second part of `LevelFormsStatement` for the
enlargement `X.full` and the unit `X.unit` takes as inputs the form
supports from the auxiliary transfers, the elliptic inputs, the covering
hypothesis, the preimage hypotheses `fullΓ`, `fullΔ` and the product
coverage. It expands the endoscopic difference at $f$ as the sum over
`L.ΓE` of $(a^{G,E}(\gamma') - a^{G,E}_{ell}(\gamma', S))\, f_G(\gamma')$.
By `read_sum` this is $a^{G,E}(\gamma) - a^{G,E}_{ell}(\gamma, S)$. The
second part of `leviLevelComparison` identifies the same difference with
`endoscopicProper`, which is `properEndoscopicRow` at $\gamma$ by
`proper_endoscopic`. Rearranging gives (10.10), with the full-group row
`fullEndoscopicRow`.

`stable_at` is the same argument for quasi-split $G$. It uses the stable
difference, the third parts of `LevelFormsStatement` and
`leviLevelComparison`, and `proper_stable`, and gives (10.11) with the
full-group row `fullStableRow`.
