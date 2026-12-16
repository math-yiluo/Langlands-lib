# Which roots enter the closure condition in Renard V.4.2(ii)?

In `Langlands.GroupScheme`, `IndivisibleUnipotentRootSubsetGroupIntersectionStatement`
asserts the reduced-point equality
\[
 G(S)\cap U(X)=U(S\cap X)
\]
when `S` is closed and `X` is unipotent in the **indivisible** relative roots.
This is the literal reading of the first proposition of Renard V.4.2, part (ii).
In V.3.4 Renard discards every root whose quotient by an integer at least two is
a root. V.3.12 applies this convention to the split component of a minimal Levi.
V.4.2 tests addition in that reduced set, including addition of a root to itself.
At the start of V.4 the root group for a retained root can still have its double
as a Lie weight.

The Lean definition follows [ClosedRootSubsetStatements](ClosedRootSubsetStatements.md).
For every field in universe `u`, connected reductive group scheme and maximal split
torus, the generic cocharacter fixes the positive roots. `IsUnipotentRootSubset`
requires closure and inclusion in a Weyl translate of these positive roots. Both
subset tests here use `RelativeRoot.indivisibleRoots i`. The three subgroup
hypotheses use the same closed minimality on all test schemes as in
`UnipotentRootSubsetGroupIntersectionStatement`. Only `G(S)` includes the torus
centralizer among its generators. `HasReducedPointIntersection` compares ranges
on every reduced test scheme. As in the full-root statement, the field scope
extends Renard's nonarchimedean local setting.

`IndivisibleIntersectionCounterexampleStatement` asserts the negation of this
universal assertion together with `UnipotentRootSubsetGroupIntersectionStatement`
at the same universe. The latter uses all relative roots in both tests. This
correction follows the outer equality in Borel–Tits 3.22(c) for closed sets,
a special case of their quasi-closed sets in the full system of §3.8.
The distinction is motivated by the example in the
[Chapter V ledger, I5](../../../notes/renard/item-ledger-v.md). In type
\(BC_2\), \(2e_1\) is omitted from the indivisible roots although it is both
\(e_1+e_1\) and \((e_1-e_2)+(e_1+e_2)\). The negation is a derived claim.
This module states the comparison and contains no proof of it.

## Sources

- D. Renard, *Représentations des groupes réductifs p-adiques*, French version
  of 9 July 2026, V.3.4, V.3.12, opening of V.4 and V.4.2, printed pp. 110,
  112 and 118 (PDF pp. 116, 118 and 124).
  `renard-2026-representations-groupes-reductifs-padiques`, SHA-256
  `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
- A. Borel and J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965),
  §§3.8 and 3.22(c), printed pp. 76–77 and 83 (PDF pp. 23–24 and 30).
  `borel-tits-1965-groupes-reductifs`, SHA-256
  `ec6674ba292deaadd77a449f4bad3750db79c0b87b117a892ef6b09bb16357ad`.
