# A single unipotent coordinate from regular germs

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–12, (1.4), and pp. 16–17, uses the Jordan decomposition of
ordinary distributions. This construction extracts the unipotent label at
a bounded lift when the quotient has simply connected derived group.
It allows the full unipotent basis on the chosen component, including
labels without a group representative.

Write \(p\) for the bounded representative and \(\bar s\) for its
semisimple image in the quotient. `BoundedRep.components` first maps
semisimplicity through the quotient. `semisimpleCentralizer` gives
connectedness of the full centralizer of \(\bar s\), and
`connected_localCentralizer` carries this to each place of \(S\).
The product of the local rational component groups is therefore trivial.
This argument uses only the representative and the quotient condition.

`InnerSlice` takes a global descendant, tests with the inherited
character, a distribution basis and a coefficient family in the given
resolved system. It requires closure of test restrictions under inner
conjugation on the distinguished component, ordinary `GermTransport`
and `BasisOn` there. The last hypothesis fixes the normalization of the
transported forms and requires descent into the unipotent span.
The equivalence `compatible_iff_of_subsingleton` now supplies the
compatibility needed by `toSystemSlice`. The invariance of regular
orbital integrals used in that equivalence concerns the quotient measures
of Arthur, *A stable trace formula I. General expansions*, §1,
pp. 18–19, (1.4).

`coordinate` inverts `neutralLabels` at the ambient label \(e\).
The bounded representative puts \(e\) on this slice. The equality
\[
   A(e) = R^{\mathrm{ord}}(a)
\]
of linear forms characterizes the resulting coordinate \(a\) by
`coordinate_iff`, since transport is injective here. Applying this
criterion to the Jordan identity for the general orbit construction
gives `term_coordinate`.

`Compares` records the two remaining arithmetic inputs at the lift,
local finiteness of unipotent classes and `OrdinaryDescent` on rational
pairs with the raw functions from the specified cases. The latter is
the ordinary comparison with matched measures used for Arthur I §2,
pp. 27–30, (2.4)–(2.6). These inputs are hypotheses.
