# Compatible Galois transport from regular Weyl transport and realization

The module `Langlands.Endoscopy.Weighted.DiagramMatchingTransportReduction`
proves

```
theorem diagramMatchingTransport_of_inputs
    (hW : DiagramRegularWeylStatement.{0, v})
    (hR : DiagramWeylRealizationStatement) :
    DiagramMatchingTransportStatement.{v}
```

So `DiagramMatchingTransportStatement` (module
`Langlands.Endoscopy.Weighted.DiagramMatchingTransport`) follows from
`DiagramRegularWeylStatement` (module
`Langlands.Endoscopy.Weighted.DiagramRegularWeyl`) and
`DiagramWeylRealizationStatement` (module
`Langlands.Endoscopy.Weighted.DiagramWeylRealization`). The theorem
applies `matchingTransport_core` (module
`Langlands.Endoscopy.Weighted.DiagramMatchingTransportCore`) to the groups of
\(\bar F\)-points of a reference diagram \(D\), where \(\bar F\) is the
separable closure of \(F\) and \(\Gamma=\operatorname{Gal}(\bar F/F)\). This
file does not prove the two input statements.

## Auxiliary results

- `diagram_smul_affinePointsTarget`: a homomorphism of group schemes over
  \(F\) commutes with the Galois action on \(\bar F\)-points. This is
  `affinePointsTarget_naturality` at the \(F\)-algebra map \(\sigma\).
- `diagram_smul_locallyConstant`: for a connected reductive \(G\) and
  \(x\in G(\bar F)\), \(\sigma\mapsto\sigma x\) is locally constant. This is
  `Langlands.Ngo.Counting.pointOrbit_locallyConstant`, with the affineness
  and smoothness supplied by `IsConnectedReductive`.
- `diagram_closedSubgroup_eq_top`: a closed subgroup \(S\le\Gamma\)
  containing the inertia subgroup `separableInertia F` and
  `diagramFrobenius F` is all of \(\Gamma\). Let \(\rho\) be restriction
  to the maximal unramified extension `inertiaFixedField F`. It is
  continuous (`InfiniteGalois.restrictNormalHom_continuous`) and sends
  `diagramFrobenius F` to the arithmetic Frobenius \(\varphi\) of
  `exists_fixedField_arithmeticFrobenius`. Then \(\rho(S)\) is compact,
  hence closed, and contains \(\varphi\). The powers of \(\varphi\) meet
  every basic open neighbourhood of every element
  (`krullTopology_mem_nhds_one_iff` and the density clause of
  `exists_fixedField_arithmeticFrobenius`). So \(\rho(S)\) is everything.
  The kernel of \(\rho\) is the inertia subgroup
  (`IntermediateField.restrictNormalHom_ker`, `fixingSubgroup_inertiaFixedField`),
  which lies in \(S\), so \(S=\Gamma\).
- `DiagramReference.isQuasiSplit_cover`: the simply connected cover
  \(D.C\) is quasi-split. Its integral model \(D.L\) is reductive over the
  henselian ring of integers with finite residue field, so it has a Borel
  subgroup (`henselianFiniteResidueQuasiSplit`). The generic fibre of that
  Borel is a Borel subgroup of the generic fibre
  (`IsRelativeBorelSubgroup.fieldPoint`), which is connected reductive
  (`IsReductive.isConnectedReductive_algebraMap`). Transport along
  `D.L.genericIso` (`IsQuasiSplit.of_iso`) then gives quasi-splitness of
  \(D.C\).

## The proof of `diagramMatchingTransport_of_inputs`

Fix \(D\) with a pinning and a fixed regular direction, an origin \(O\), and
the data of the target. `DiagramRegularWeylStatement` at \(O\) gives the
three regular Weyl clauses of `matchingTransport_core`. The groups are
\(G=D.G(\bar F)\), \(H=D.H(\bar F)\), \(C=D.C(\bar F)\), \(T=D.T(\bar F)\) and
\(U=D.U(\bar F)\). The maps are \(v\) induced by \(D.p\gg D.i\gg D.incl\),
\(i\) by \(D.t\), \(j\) by \(D.u\), and \(q\) = `diagramExtensionPoints D.ξ`.
The subgroup \(R\) is the image of \(D.R(\bar F)\). Further, \(\delta_0=O.\delta\),
\(I\) is the inertia subgroup, \(\varphi\) = `diagramFrobenius F`, and
\(z=Z.z\). The remaining hypotheses come from these results:

- Equivariance of \(v,i,j\) is `diagram_smul_affinePointsTarget`. For
  \(\theta\) = `B.ad O.δ`, the field `O.action` identifies \(\theta\) with
  the map induced by \(D.\theta\). Also \(\theta\circ v=v\) because
  \(D.incl\gg D.\theta = D.incl\) (`IsConnectedFixed.comp_eq` for
  `D.neutral`).
- \(i\) and \(j\) are injective because maximal tori are closed subgroups
  (`DiagramGeometricClassProof.affinePointsTarget_injective`).
- The centralizer of \(j(U)\) lies in \(j(U)\)
  (`DiagramGeometricClassProof.mem_range_of_commute`; \(\bar F\) is
  infinite in characteristic zero).
- Local constancy is `diagram_smul_locallyConstant` for `D.redG` and
  `D.redH`, and density is `diagram_closedSubgroup_eq_top`.
- Inertia is the field `D.inertia`, and the Weyl comparison is the field
  `D.weyl`.
- Realization is `DiagramWeylRealizationStatement` with
  \(K=\bar F\), an algebraic closure of \(F\) because \(F\) is perfect, and
  the maximal torus \(D.r\) of the quasi-split group \(D.C\).
- Centrality of \(i(z_\sigma)\) and \(j(q z_\sigma)\) is `Z.center` and
  `Z.centerH`.

The element \(c\) produced by `matchingTransport_core` satisfies
`D.CompatibleTransport c g h`.
