# Reduction of the small-degree spherical Whittaker assertion

`kpThetaSphericalWhittakerRankOneKFiniteSmallDegree_of_inputs` proves
`KPThetaSphericalWhittakerRankOneKFiniteSmallDegreeStatement` assuming
`KPExceptionalResidueKFiniteStatement` and
`KPQuadraticExceptionalWhittakerUpperBoundStatement`. These hypotheses
supply the analytic properties of the residues and the local dyadic upper
bound respectively.

For fixed cover data, `kpThetaSphericalWhittakerRankOneKFiniteProperties_of_smallDegree`
bundles the given character as a unitary additive character. The membership
criterion for `kpArchimedeanFiniteEisensteinSections` converts the hypotheses
on the Eisenstein family, its meromorphic continuation and its residue to
the form used in the compact-finite residue properties. Each residue is then
continuous and rationally invariant. These properties pass to their span
because they define a submodule.

By `rank_kpWhittakerFunctionals_le_one_of_smallDegree`, the selected local
realizations all have Whittaker rank at most one. Applying
`exists_dual_kpRealizationTensorSpace_of_local_bounds` to these spaces gives
a form independent of the intertwiner and the evaluation point. For an
intertwiner into the residue span we use the submodule inclusion above.
Only the identity of the projected coordinates at the selected places is
needed for evaluation. In these degrees this argument gives the spherical
conclusion even without using the level condition on the image or the
integrality condition elsewhere.

This proves the conditional factorization corresponding to Kazhdan and
Patterson, *Metaplectic forms*, p. 126, by finite-place uniqueness at the
selected places. The final specialization uses the rational lift constructed
from the number field data and the compact-finite residue hypothesis at
matrix size $r+1$.
