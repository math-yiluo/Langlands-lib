# Sections of the inverse limit of the analytic Harris torsion sheaves

Throughout, `LocallyConnectedSpace C.Domain` is assumed.

`cmHarrisTopologicalIntegralCoefficientSheaf` is the limit, in sheaves of modules over the
coefficient integers on the complex points `Xcl` of the level `U`, of the diagram of
analytic torsion coefficient sheaves `cmHarrisComplexTopologicalCoefficientSystem`.

## The integral section cone

Fix an open `O` of `Xcl`. For each uniformization copy `j`, `IL(O,j)` denotes the
integral Betti sections `cmHarrisIntegralBettiLocalSections` on the component open
`cmHarrisCoefficientComponentOpen O j`.

- `cmHarrisIntegralBettiSectionProductCone O` is the cone with vertex `∀ j, IL(O,j)` over
  the diagram `cmHarrisBettiSectionProductSystem O` of products of finite Betti section
  modules. Its projections are the lattice reductions `cmHarrisBettiLatticeReduceDiagram`
  in each copy.
- `cmHarrisIntegralBettiSectionProductConeIsLimit O` proves that this cone is a limit
  cone. A cone over the product diagram gives, in each copy, a linear map to compatible
  families of finite sections. `cmHarrisBettiSectionLimitEquiv` identifies these families
  with the integral sections. The factorization and uniqueness follow from this
  equivalence.

## Sections of the limit sheaf

- `cmHarrisTopologicalIntegralSectionsIso O` identifies the sections over `O` of the
  limit sheaf with `∀ j, IL(O,j)`. Evaluation at `O` preserves limits
  (`preservesLimitIso`). The finite section diagram is identified with
  `cmHarrisBettiSectionProductSystem O` by `cmHarrisTopologicalCoefficientSectionProductIso`,
  and the limit is compared with the limit cone above.
- `cmHarrisTopologicalIntegralSectionsIso_proj` says that the isomorphism followed by
  reduction at stage `i` equals the limit projection at stage `i` followed by the finite
  section isomorphism.
- `cmHarrisTopologicalIntegralSectionsIso_restrict` says that the isomorphism commutes
  with restriction to a smaller open `O' ≤ O`, the integral sections being restricted by
  `cmHarrisIntegralBettiLocalSectionsRestrict`. Both sides are compared through all
  reductions (`cmHarrisBettiSectionLimitEquiv` is injective), using
  `cmHarrisBettiLatticeReduce_restrict`, naturality of the limit projection and
  `cmHarrisTopologicalCoefficientSectionProductIso_restrict`.
