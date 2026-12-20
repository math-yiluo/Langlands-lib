# Uniform control by the phase space of triples

`planeWignerBlock` consists of the permutations on Wigner tests which are
covariant with some member of a prescribed family of permutations of phase
triples. `HasFramePhaseBounds.plane_wigner` transfers the uniform bounds
of `HermitianWignerUniform` to this block for a nonempty diagonal index set.

Every real projection decreases the maximum norm. Conversely, bounds on
all projected norms bound each diagonal coordinate and the common
hyperbolic pair. This transfers the same real growth constant. For a
compact set of finite phase points take the finite union of its projections
and apply the common image bound on triples. The product of the resulting
compact sets maps continuously to the full finite phase space by taking each
diagonal coordinate from its own projection and the hyperbolic pair from
one fixed projection. Its compact image contains every transformed point.

Apply `HasWignerDecay.transport` to the inverse phase permutations using
these forward bounds and the covariance identity. `HasWignerDecay.plane_original`
and `HasTestDecay.planeBox` now give one majorant throughout the block for
each starting test. In particular the local bound works for any topology on
the group of test permutations.

`exists_planeWignerLift` lifts words in the rotation and rational shears by
induction on subgroup closure. `exists_planeWignerCover` then applies
`hasFrameLeviReduction` to the real action. The lifted word and the
rational right multiplication move the action into a large dilation times
one uniformly bounded block. The modulation parameter in the real action
is converted from radians to cycles as in `adelicPlaneModulation_box`.
