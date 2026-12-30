# Restricting two expansions to one cutoff test

`Langlands.Stabilization.mwClassLocalization` proves
[`MWClassLocalizationStatement`](MWClassLocalization.md). For each inner
entry separately, `ClassLocalization.restrict` constructs a
[`RestrictionFromUnits`](MWUnitTransfer.md) witness at the original set
of places \(V\). Its ordinary test is \(t=\mathrm{cut}(\mathrm{raw}(f))\).
The coordinate expansions, cutoffs and their action on the rows are
hypotheses throughout.

## Summing the labelled rows

For each part \(p\in P\), let \(R_p\) be its finite support. Write
\(a_{px}\) for a coefficient, \(b_{px}\) for the uncut evaluation and
\(t_{px}\) for the cutoff evaluation. A row has either a label in the
finite set \(C\) or no label. If the cutoff preserves the labelled
rows and kills the others, `regroup` gives
\[
  \sum_{c\in C}\sum_{p\in P}
    \sum_{\substack{x\in R_p\\ \mathrm{tag}(p,x)=\mathrm{some}(c)}}
      a_{px} b_{px}
  = \sum_{p\in P}\sum_{x\in R_p} a_{px} t_{px}.
\]
Move the sum over \(c\) inside both other sums. For a fixed row, exactly
one term survives if it has a label. Otherwise every term vanishes.
This argument also applies when \(C\) is empty.

* **Invariant expansion.** Evaluate `Input.invariant` on \(f\) by summing
  `rational` over `rationalClasses O`. Use `regroup` on the support of
  `invariant orbital p` with the label of each semisimple index and the
  law `retain`. The result on each part is the evaluation of
  `invariantBlocks orbital p` on \(t\). Indeed, `eval_block` recovers
  the block from its basis coordinates by `linearCombination_repr`
  and evaluates the resulting finite linear combination.
* **Child expansions.** For each proper datum \(j\), take the linear map
  \(\mathrm{extend}_j=\mathrm{localize}_j\circ\mathrm{original}_j\).
  On any child test \(g\), `union_eval` evaluates `Term.unionSum` as
  the sum over the corresponding endoscopic classes above \(O\).
  Expand each class by `childExpansion`. Apply `regroup` on the support
  of `lowerFibre orbital p` using `lowerLabel` and `lowerRetain`. This
  gives the lower sum with `auxiliaryAt` evaluated on
  \(\mathrm{extend}_j(g)\). The equivalence \(\sigma\) on proper data
  supplies the required embedding and `weight` gives its weight identity.

## Transfer at the same places

Now take \(g=\mathrm{lowerTest}(i,j,f)\). For a regular product row \(r\),
write \(B_r\) for the target orbital evaluation and \(D_r\) for the
source transfer row. Given the original matching pair \((x,y)\) and the
cutoff pair \((x',y')\) from `regular`, `cut_match` uses `SameMultiplier`
to obtain
\[
  B_r(y')=a_r B_r(y)=a_r D_r(x)=D_r(x').
\]
The multiplier may be zero. Since `level` identifies the place sets,
`transition_self` makes both tensor transitions identities. The zero
families in `unit_lift` supply unused factors, as there are no added
blocks. The source restriction of \(x'\) is \(t\), and the target
restriction of \(y'\) agrees with \(\mathrm{extend}_j(g)\) modulo the stable
kernel. This gives `UnitLift.old`. Surjectivity of \(\sigma\) rules out
any new datum.

## The common test

For the two specified MW classes, apply `restrict` separately with the
two coordinate systems. For heterogeneously equal test classes \(f,g\),
the raw maps satisfy \(a(f)=b(g)\). Hence the first witness uses
\(\mathrm{cut}(a(f))=\mathrm{cut}(b(g))\), exactly the test required by
the second witness. This last step needs no identification of the two
bases or of their labels.
