# Graded morphisms and sections at the geometric point

On the separably closed point, the derived unit is the regular module in
degree zero. Sections there are exact and represented by the regular module,
so morphisms out of the unit shifted by `-i` identify with sections of the
`i`-th cohomology module. `gradedHomIsoPointSections` constructs this
identification using shift adjunction and the projective single-complex
formula. The scalar calculation identifies the scalar action on the derived
unit with the action on the regular module, giving a natural linear
isomorphism.

`adicEquivCompPointSectionsIso` identifies sections of the condensed module
corresponding to an adic sheaf with its adic global sections. The proof uses
evaluation at the terminal pro-étale object and the formula for scalar action
there. The constructions are derived from the `weil-conjectures` graded
morphism and point section functors and supply the point comparison in Joint 5
of the [λ-adic bridge note](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).
