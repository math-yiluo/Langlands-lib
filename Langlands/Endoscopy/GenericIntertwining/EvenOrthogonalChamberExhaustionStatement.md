# Parabolics with a block Levi in even special orthogonal groups

`EvenOrthogonalChamberExhaustionStatement` identifies two sets of
`LeviParabolic` decompositions in the connected matrix group
\(SO_{2m+2}(F,d)\). Fix cuts `c` and the Levi \(M\) of the flag
`⟨c, none⟩`. Its residual factor is \(SO_{2(m-\mathrm{last}(c))+2}\).
If the last cut reaches \(m\), the hypothesis requires \(d\) to be a
nonsquare. Thus the residual group may be an anisotropic binary torus.

* `parabolicsWithLevi` uses simultaneous conjugation of the standard
  Levi subgroup, parabolic subgroup and unipotent radical, with the
  conjugated Levi equal to \(M\).
* `EvenOrthogonalGroupScheme.localChamberParabolics` uses integral
  self-dual labels with exactly the equalities of the standard label
  for `c.widen`. Each label defines block triangular and block unipotent
  subgroups of the general linear group, pulled back to the matrix group.

Equality includes the radicals. There is no uniqueness condition on the
labels. The widened cuts keep the middle binary plane in the central
block. For a split binary residual group the split center also acts
on the two isotropic lines of that plane, so these labels alone need
not give every chamber. The split binary case is outside the statement.

## Origin

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups* (2013), §2.3, p. 80, uses the set of all
parabolics with Levi component \(M\) for the same-Levi normalization.
The statement expresses that indexing set in the matrix coordinates of
`Langlands.Global.EvenOrthogonalChamberLocalization`. The expected
identification comes from the action of the split center on the GL
blocks, their duals and the residual space. A regular cocharacter orders
the blocks with opposite weights on dual blocks and zero on the residual
space. The module states this identification without proving it.
