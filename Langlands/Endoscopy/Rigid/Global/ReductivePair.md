# Completion of a global reductive pair

For the localization diagram in Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §3.8,
Theorem 3.8.1, each global pair \(Z\to G\) gives a local pair at each
place. `completedReductivePair X v` pulls back all five groups and four
maps in `Rigid.ReductiveObject`, including the quotient \(G\to G/Z\)
and the simply connected cover of the derived subgroup.

`reductivePair_valid` shows that in characteristic zero it suffices to
check the geometric point conditions over a single algebraic closure.
`ReductiveQuotientProof` identifies the scheme quotient using these
conditions. `ReductivePullback` then gives surjectivity and the specified
kernel on points over any algebraically closed extension.

`completedReductivePair_valid` applies this argument to an algebraic
closure of the completion. The comparison of points under base change
transports the surjectivity and kernel statements. Field extension
preserves connected reductivity and the simply connected derived cover,
and pullback preserves monomorphisms, finiteness and centrality.

`reductiveLocalization` maps the global `H1sc` to the local
`Rigid.AbelianizedH1` for these base-changed data. Its well-definedness
uses `ScRelation.localize` and preservation of the composite of the
cover with the derived inclusion. `reductiveLocalization_mk` computes it
on classes coming from the original pointed set.
