# Basic structure of \(U(n-1,1)\)

`clozelNoncompactUnitary n` is the real reductive group \(U(n-1,1)\): the
unitary group of the involution \(\sigma\) =
`ClozelRealPlace.noncompactInvolution n` of the real algebra
\(\mathrm{Unit}\to M_n(\mathbb C)\), \(\sigma(X)=JX^{*}J\) with
\(J=\operatorname{diag}(1,\dots,1,-1)\). This module records four
structural facts used when Harish-Chandra's discrete-series theory is
applied to it.

- `clozelNoncompactUnitary_isInnerType`: the group is of inner type.
  Its real points are connected
  (`clozelNoncompactUnitaryConnectedRealPoints`), and
  `connectedRealPointsInnerType` turns connectedness of the real points
  into the inner-type condition.
- `clozelNoncompactUnitary_zeroGroup`: \({}^0G=G\). This is the last
  component of `generalLinearStructure n`.
- `connectedSpace_clozelNoncompactUnitary` and
  `connectedSpace_clozelNoncompactUnitary_zeroGroup`: for \(0<n\) the
  group, and hence \({}^0G\), is connected. Writing \(n=r+1\), this is
  `harrisUnitaryConnectedness` for one place; for \({}^0G\) the subgroup
  is \(\top\), whose carrier is the connected whole space.
- `mem_clozelNoncompactUnitary_lieAlgebra`: the Lie algebra
  (the \(X\) with \(\exp(tX)\in G\) for all real \(t\)) is
  \(\{X \mid X+\sigma X=0\}\). If \(\exp(tX)\in G\) for all \(t\), then
  \(\exp(tX)\,\exp(t\,\sigma X)=1\) because \(\sigma\) commutes with the
  exponential; differentiating at \(t=0\) gives \(X+\sigma X=0\).
  Conversely, if \(\sigma X=-X\), then
  \(\exp(tX)\,\sigma(\exp(tX))=\exp(tX)\exp(-tX)=1\).

Two general facts about the group \({}^0G\) of a real reductive group
\(G\) with \({}^0G=G\) are proved in `RealReductiveGroup`:
`zeroReductive_zeroGroup_eq_top` (the group \({}^0({}^0G)\) is all of
\({}^0G\): a continuous character of \({}^0G\) composed with
\(G\to{}^0G\) is a character of \(G\)) and `zeroReductive_lieAlgebra_eq`
(\({}^0G\) and \(G\) have the same Lie algebra). `topSubgroupEquiv` is the
isomorphism of topological groups between a group and a subgroup equal to
\(\top\).

The group itself is defined in `Instances/Unitary.lean`. The description
of the Lie algebra of a linear group by one-parameter subgroups is the
standard one (Knapp, *Representation Theory of Semisimple Groups*, 1986,
Chapter I).
