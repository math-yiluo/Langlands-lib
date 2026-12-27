# Opposite induction from a Levi in the identity component

Let \(H\) be the open normal subgroup of index two in \(G\), with a
matching rational realization and terminal complex. Suppose the common
Levi \(M\) of the two parabolics lies in \(H\). Write \(R,Q\) for the
standard and opposite inductions in the given chart. On finite-length
smooth representations of \(M\), `OppositeChart.assembledInside` gives
\[
  D_G R \simeq Q D_M,
\]
where \(D_G\) assembles the full terminal functors by connected support
rank and \(D_M\) is the connected rational Aubert functor. This derives the
component comparison in the two-support case from the connected
comparison of AGIKMS, Theorem B.2.3(5), and the extended terminal complex
of §§B.4–B.5.

The connected rank decomposition splits each coefficient into functorial
retracts of finite length. On the rank \(t\) retract, `inductionRank_of_rank`
and `inside_restrictionRank` show that both supports on restriction have
rank \(t\). Thus `Matches.assembledOn` gives the full terminal quotient in
degree \(\#\Delta_G-t\). The natural comparison `insideIso` uses the
connected map on the first support and its transport by the full action
on the second. The latter action includes the orientation sign. Gluing
these comparisons along the block projections proves naturality for maps
of coefficients, even between objects involving several ranks.

`assignedAssembledInside` follows the comparison by opposite induction
of a chosen isomorphism from the connected Levi dual to its model.
The resulting `AssembledComparison` uses the trivial quotient character.
Its `fullEndomorphisms` and `images` constructions use this same comparison
for the transport of endomorphisms and the assigned summand maps.
