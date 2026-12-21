# Split center signs for induction and the assigned dual

AGIKMS (arXiv:2410.13504v3), §4.2 uses the absolute split rank of a
supporting Levi for the sign of the assigned dual and the fixed split
rank for the terms of the outer virtual character. This module derives the
correction between those conventions and the signed terminal model of
Appendix B. The ranks and their geometric interpretation are input data.

## Induction

Write \(Z=(z,f)\) for the split center rank and its fixed rank, with
\(f\le z\). For the nontrivial quotient character \(\delta\),
`CenterRanks.correction` is \(\delta^{z-f}\). In particular it is trivial
on the identity subgroup. `levi` adds \(|p|\) and the number of orbits of
\(p\), respectively, to the two ranks. Here \(p\) is the set of removed
simple roots. For a stable cut `transfer` proves
\[
  \operatorname{orientationSign}(a,p)
     (-1)^{z_{\mathrm{Levi}}-f_{\mathrm{Levi}}}=(-1)^{z-f}.
\]
The proof multiplies by \((-1)^{|p|}\) and uses the orbit-count identity.
`normalize` applies this to a twisted trace comparison with the Levi
correction, as in `ComponentEuler.trace_of_expansion`.

For pointwise fixed removed roots the discrepancy is unchanged. For a
single exchanged pair and any number of other fixed roots, the larger of
the exchanged roots is the unique omitted orbit representative. Thus the
discrepancy increases by one and the extra sign cancels the orientation.
For the split orthogonal plane \(Z=(1,0)\), `split_plane` identifies the
correction as \(\delta\). Twisting a particular representation can still
give an isomorphic representation.

## Assigned summands

`ComponentEuler.StableTerms` asks that the outer virtual distribution of
the given `LocalGroup.AubertModels` on tests vanishing on the identity
subgroup be the sum of stable natural traces, each weighted by
\((-1)^{f+\#\text{orbits}}\). The tests on the subgroup are
\(k\mapsto F(\epsilon k)\), with Haar measure induced from the full group.

`outer_of_stable` uses `terminal_trace` with the actual packet model and
an equivariant realization of its full terminal representation.
Admissibility on the open subgroup implies full admissibility.
`character_of_vanish_on` converts the twisted trace to the full character.
With terminal degree \(m\) and assigned rank \(m+z\), the remaining scalar
is exactly \((-1)^{z-f}\). Given the assignment computation,
irreducibility and a nonzero connected intertwiner to the assigned model,
`summand_of_stable` supplies `ComponentAssignment.Summand` for this same
quotient character. The restriction may be reducible. The common twist
can therefore be used on both the comparison and its summands when the
corresponding trace and specialization hypotheses hold.
