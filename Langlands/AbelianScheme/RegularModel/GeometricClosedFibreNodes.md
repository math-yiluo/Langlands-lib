# Multicross points on a geometric closed fibre with smooth components

`isOrdinaryDoublePoint_of_modelClosedFibre_multicross` uses the actual
closed fibre components of `RegularModelNumericalData`. If those
components are smooth and the geometric fibre has dimension at most
one, every multicross point of that fibre is a node.

The image of a point of the geometric fibre lies in an irreducible
component of the closed fibre. Pull that reduced component back to
the geometric fibre. The point belongs to the pullback by the range
formula for scheme pullbacks, and the pullback is smooth over the
algebraic closure. Since the component ideal in the total model
is invertible, its extension to the geometric fibre is locally
principal. The lemma
`isOrdinaryDoublePoint_of_isMulticross_of_smoothSubcurve` then gives
an isomorphism of the completed local ring with `NodeRing`.

The smooth components are the outcome of the equality analysis
in the Stacks Project, *Semistable Reduction*, version `ed88ff78`,
literature ID `stacks-project-ed88ff78-semistable-reduction`,
SHA-256 `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`,
Lemma 11.10 (tag 0CEE, p. 45). In Sections 16 and 17 (tags 0CEG
and 0CEI, pp. 55–58) the source deduces nodality from the Gorenstein
condition. The Lean proof uses the smooth component to bound the number
of generators of the completed maximal ideal, with the branch
calculation in *Algebraic Curves*, version `ed88ff78`, literature ID
`stacks-project-ed88ff78-algebraic-curves`, SHA-256
`c4e3d4c0fc533a3d46ce07c1bd6ec49f03e02c131da30ed275ada4bc9f82c030`,
equation (16.0.1) and Definition 16.2 (tags 0C1U and 0C1W, p. 34).
