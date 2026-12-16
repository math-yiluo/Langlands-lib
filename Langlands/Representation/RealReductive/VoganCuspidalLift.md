# Changing universes in the cuspidal derived presentation

`cuspidal_derived_of_model` starts with an admissible Hilbert representation
of the zero Levi and a Harish-Chandra model of it realized by standard
induction. The model may have its own carrier universe. The standard input
lives in the maximum of the group, algebra and Hilbert universes. Normalized
induction on the original Hilbert space then has the derived presentation
along `cuspidalMap` with `cuspidalInput` in the degree of the theta-stable
parabolic.

The construction is internal to the comparison of induction procedures.
`hilbertPairEquiv` restricts an isometric equivalence intertwining two Hilbert
actions to their smooth compact-finite vectors. The compact intertwining
identity follows on underlying vectors, and `harishChandraSpaceMap_lie`
gives the differential identity. An arbitrary Harish-Chandra model is
equivalent to the canonical one by the compact action formula and uniqueness
of the infinitesimal action.

Transport the inducing representation along the isometric equivalence with
its universe lift. Admissibility passes along the inverse isometry. The two
comparisons above transport the standard induction to the lifted model, to
which `cuspidal_derived` applies. Finally `normalizedInductionCoeffEquiv`
induces an isometric equivalence back to the original normalized induction.
Restricting it to the canonical pair modules transports the cohomology output
without changing the input or the degree.
