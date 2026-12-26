# Regular unitary orbits: proof of relative openness

The theorem `unitaryOrbitOpen` proves `UnitaryOrbitOpenStatement` from
`Langlands.Endoscopy.Generic.UnitaryOrbitOpen` by applying `regularFiber`
from `Langlands.Endoscopy.Generic.RegularFiber`.

The local field $F$ is given the complete normed field structure
`LocalGalois.localNormedField F`. The quadratic extension `Extension a`
carries the spectral norm of `LocalField.FiniteExtension.normedField`,
the same structure as in the statement, and the corresponding normed
$F$-algebra structure. As a finite-dimensional normed space over the
complete field $F$ it is complete (`FiniteDimensional.complete`), and its
topology is the $F$-module topology (`isModuleTopologyOfFiniteDimensional`).
The lemma is applied with $n$ in place of its bound, for matrices of size
$n+1$, so the size condition $n+1\le n+2$ holds. The remaining data are:

- the involution is the conjugate transpose, as the $F$-linear map
  `UnitaryLowerRank.sigma`. The matrices over `Extension a` carry the
  $F$-module topology (`isModuleTopology_matrix`), and an $F$-linear map
  between spaces with the module topology is continuous
  (`continuous_of_linearMap'`). Conjugate transpose fixes $1$, reverses
  products and is its own inverse;
- the form matrix is the signed antidiagonal matrix `UnitaryLowerRank.J`,
  which is invertible by `UnitaryLowerRank.gram_unit` and is preserved by
  conjugate transpose up to sign by `UnitaryLowerRank.gram_sign`;
- every element of `lieSpace a (n+1)` satisfies the skew equation by the
  definition of this subspace, and `unitaryAdjoint a (n+1)` acts by
  conjugation by definition;
- by `unitary_mem`, every isometry of the form lies in the unitary group,
  so the condition on isometries near the identity holds everywhere;
- every nilpotent matrix of size $n+1$ satisfies $x^{n+1}=0$ by the
  Cayley–Hamilton bound `NilpotentString.power`.
