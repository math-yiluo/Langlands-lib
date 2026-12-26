# Regular even orthogonal orbits: proof of relative openness

The theorem `evenOrbitOpen` proves `EvenOrbitOpenStatement` from
`Langlands.Endoscopy.Generic.EvenOrbitOpen` by applying `regularFiber`
from `Langlands.Endoscopy.Generic.RegularFiber`.

The local field $F$ is given the normed field structure
`LocalGalois.localNormedField F`, which is complete by
`LocalGalois.localNormedField_complete F`. The lemma is applied with
$E=F$, so the module topology condition and finite dimensionality hold
trivially. The remaining data are:

- the involution is the transpose, which is continuous, fixes $1$,
  reverses products and is its own inverse;
- the form matrix is the Gram matrix `gram m d`, which is invertible and
  symmetric by `EvenLowerRank.gram_unit` and `EvenLowerRank.gram_symm`;
- every element of `lieSpace m d` satisfies $x^{\mathsf T}b+bx=0$ by the
  definition of this subspace, and `evenAdjoint m d` acts by
  $g\cdot x=gxg^{-1}$ by definition;
- the matrix size $2m+2$ equals $n+2$ for $n=2m$, and every nilpotent $x$
  in `lieSpace m d` satisfies $x^{2m+1}=0$ by the first conclusion of
  `evenRegularRank`.

It remains to show that every isometry $u$ of the Gram form close enough
to the identity lies in `evenPoints m d`, that is, also has determinant
one. Taking determinants in $u^{\mathsf T}bu=b$ gives
$\det(u)^2\det(b)=\det(b)$, and cancelling the nonzero $\det(b)$ gives
$\det(u)^2=1$, so $\det(u)=\pm 1$. Since $F$ has characteristic zero,
$1\ne -1$, so the points of $F$ different from $-1$ form an open
neighborhood of $1$. The determinant is continuous on the invertible
matrices and equals $1$ at the identity, so $\det(u)\ne -1$, hence
$\det(u)=1$, for all $u$ in a neighborhood of the identity.
