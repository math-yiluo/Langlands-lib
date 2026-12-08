# Transport of meromorphic families in the compact picture

`MeromorphicFamily.exists_comp_of_compactConstant` composes a meromorphic family of
archimedean intertwining maps with two parameter-dependent maps of Harish–Chandra
modules, one on the source and one on the target. Each outside map acts on compact
restrictions by its map at the zero parameter after changing the input exponents.
The composite presentation keeps the original denominator and composes the three
numerator maps at each parameter.

Compact restriction is injective. For each outside map, the proof uses the inverse
on its image to define a linear map from the image to the corresponding induced
space at the zero parameter. Linear extension gives a map on the whole compact
chart with values in that induced space. In particular every chart input to the
composite is sent to a genuine compact restriction before applying the original
chart numerator. Admissibility of the blocks in the original target then gives a
finite-dimensional range for each fixed input. Applying
`MeromorphicFamily.differentiable_comp_chartNumerator` with the constant
postcomposition chart proves holomorphy of the composite chart evaluations.
The identities on compact restrictions follow because changing exponents fixes
those restrictions.

This algebraic transport formalizes the passage between compact realizations
needed when using induction in stages in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.11, p. 641. Its hypotheses concern the compact
actions of the outside maps and apply independently of any integral formula.
