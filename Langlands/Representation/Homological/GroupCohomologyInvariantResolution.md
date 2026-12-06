# The natural group cohomology comparison for an acyclic resolution

Let \(k\) be a commutative ring and \(G\) a group. A
`GroupCohomologyInvariantResolution` consists of short exact sequences of
\(k\)-linear \(G\)-representations
\[
0 \longrightarrow Z^i \longrightarrow C^i
  \longrightarrow Z^{i+1} \longrightarrow 0
\]
with \(H^r(G,C^i)=0\) for \(r>0\). For \(j=i+q\),
`invariantsToGroupCohomology` maps the \(G\)-invariants of \(Z^j\) to
\(H^q(G,Z^i)\). This is the inverse of `H0Iso` followed by the successive
connecting homomorphisms in the long exact cohomology sequences.

The map is surjective in every degree. For \(q>0\) its kernel is the image of
the invariants of \(C^{j-1}\). In degree one this follows from exactness at
\(H^0(G,Z^j)\) and naturality of `H0Iso`. Each higher-degree connecting
homomorphism in the composite is an isomorphism by acyclicity. This gives
the comparison behind `nonempty_groupCohomologyEquivInvariantResolution` with
an explicit map. A family of short exact sequence maps that agrees on each
shared cycle representation commutes with the comparison, by
`groupCohomology.δ_naturality` and induction on \(q\).
