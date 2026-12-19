# Proof of the central shift expansions

`Langlands.Endoscopy.Weighted.Unramified.weightedShift` proves
[`WeightedShiftStatement`](WeightedShift.md). The theorem
`weightedShift_of` derives it from two statements of the Library,
`LogGerm.LogarithmicDescentStatement` ([page](LogGerm/LeviRecursion.md))
and `CentralSumStatement` ([page](EquisingularComparison.md)).
`weightedShift` applies it to `LogGerm.logarithmicDescent`, proved in
`Langlands.Endoscopy.Weighted.LogGerm.LeviRecursionProof`, and to
`centralSum`, proved in
`Langlands.Endoscopy.Weighted.EquisingularComparisonProof`.
Only the conjuncts `ExpansionLinearStatement` and
`LeviRecursionStatement` of the logarithmic descent are used.

The source is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1 (2016), II.4.7(1)–(3), p. 307
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
There (1) and (2) give the expansion of $a\mapsto r_M^G(a\gamma)$ with
constant term $r_M^G(\gamma)$, by the argument of II.3.2 and the descent
II.4.1(1), and (3) obtains the stable expansion by induction from the
definition II.3.2(4). The Lean proof follows this order. It does not use
the distribution-valued coefficients $\rho_J$: the constant is produced by
the finite substitution `LeviDiagram.approximate`.

## Calculus of expansions

* `expansion_congr_nhds`: `Expansion S d f c` depends only on $f$ near
  one, since every bound in `SavingAt` is an eventual bound near one.
* `general_of_mem_domain`: a point of `domain S d k` with $k>0$ is in
  general position. Indeed $N(\alpha(a)-1)>k\,d(a)\ge 0$ for $\alpha\in S$,
  where $N$ is `residueNormalizedAbsoluteValue F`, so $\alpha(a)\ne 1$.
* `expansion_sum`, `expansion_linComb` and `expansion_sub`: finite sums,
  finite linear combinations $\sum_i z_i f_i$ and differences of expansions
  are expansions with the same combination of the constants. They follow
  from `ExpansionLinearStatement` by induction on the finite set.

## Ordinary terms

Fix `D : WeightedDescent A S` realizing `R` with the shifts `shift`, and a
generator $\gamma$. Put $b_L=$ `(D.coefficient γ L).value`,
$f_H(a)=r_M^H(a\gamma)$ and $c_H=r_M^H(\gamma)$, where $r_M^H$ is
`(D.form H).r`. The theorem `ordinaryShift_of` applies
`LeviRecursionStatement` to `D.diagram` with these $b$, $f$ and $c$.

* `BasisSum.value_mem_positiveSpan`: each $b_L$ is a real combination of
  monomials of permitted families of the positive length `rank`, so it lies
  in `positiveSpan F (D.diagram.roots L)`. The length is positive by
  `WeightedDescent.positive`.
* `WeightedDescent.deformation_eq`: since the shifts preserve the span,
  $a\gamma$ lies in it, and `Descends` rewrites each induced term
  $r_L^H((a\gamma)^L)$ as $\sum_R d_M^H(L,R)\,r_M^R(a\gamma)$. Hence the
  deformation sum of `Estimate` equals $f_H(a)$ plus
  `D.diagram.correction b f H a`.
* The exponent $e$ and the constant $C$ of `Estimate` then give
  `SavingAt S d e` for $c_H-(f_H+\text{correction})$ on every admissible
  domain, because admissible points are in general position. This is the
  row hypothesis `Equivalent S d (fun _ => c H) (f H + correction)`.

`LeviRecursionStatement` with $n=|S_H|$ gives the two assertions on
generators: `approximate` differs from $c_H$ by an element of the positive
span for $S_H$, and $f_H$ is equivalent to it. It also gives
`Expansion S d f_H c_H`. At the top row `D.form D.top = R`, so
$a\mapsto R.r(a\gamma)$ has an expansion with constant $R.r(\gamma)$.
For an arbitrary element of `D.space`, `Submodule.span_induction` and the
linearity of $\gamma\mapsto(a\mapsto R.r(a\gamma))$ and of
$\gamma\mapsto R.r(\gamma)$ reduce the expansion to the generators, the
zero element, sums and scalar multiples. These cases are the three
clauses of `ExpansionLinearStatement`.

## Stable and endoscopic terms

In `stableShift_of`, fix a node $n$ and the data of
`Auxiliary.ShiftData`: cosets $P$, descent data $W$ and lifted shifts.
`CentralSumStatement` applied to the resolution of $\delta$ gives
$$\mathrm{average}(\delta)=\sum_{x\in P}\chi(x)^{-1}
 r\bigl(\mathrm{atCenter}\,x\,\delta\bigr).$$
Near one the same cosets resolve $a\delta$, and the lifts satisfy
$\mathrm{atCenter}\,x\,(a\delta)=\mathrm{liftShift}\,a\,
(\mathrm{atCenter}\,x\,\delta)$ for all $x\in P$ simultaneously (a finite
intersection of neighborhoods). So the same identity for $a\delta$ holds
near one. The ordinary part applied to $W$, the auxiliary ordinary form
and the lifted shifts expands each summand with constant
$r(\mathrm{atCenter}\,x\,\delta)$, since this lift lies in `W.space`.
`expansion_linComb` and `expansion_congr_nhds` give the expansion of the
average with constant $\mathrm{average}(\delta)$.

The stable form `Tower.s` satisfies
$s_n=\mathrm{average}_n-\sum_i w_{n,i}\,s_{\mathrm{child}(n,i)}$ by its
defining equation. Strong induction on `E.dim`, which decreases along each
edge, gives an expansion of $a\mapsto s_n(a\delta)$ with constant
$s_n(\delta)$, using `expansion_sub` and `expansion_linComb`. Finally
`Tower.rE` is the finite combination $\sum_i w_i\,s_{\mathrm{root}(i)}$,
so its expansion with constant `E.rE root weight δ` follows from
`expansion_linComb`.
