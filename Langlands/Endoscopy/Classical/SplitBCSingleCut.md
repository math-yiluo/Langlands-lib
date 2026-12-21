# Levi coordinates for a single isotropic subspace in split types B and C

For the symplectic or split odd special orthogonal group of rank \(n\)
over a finite extension \(F\) of \(\mathbb Q_p\), let \(i\in\mathrm{Fin}\,n\)
and \(k=i+1\). `EvenOrthogonal.Cuts.single` selects just the dimension
\(k\). The lemmas `last_single` and `width_single` compute the endpoint
and width. The construction includes \(k=n\) and has no index in rank
zero.

`SplitBC.singleLevi_flag` identifies the subgroup of points with the
stabilizer of the initial \(k\)-space by specializing the general flag
criterion. `singleLevi` gives its `CoTempered.ClassicalLevi` data. It
retains the block Levi, unipotent radical, semidirect decomposition and
closedness of the radical from `standardParabolic`. Its topological
group isomorphism to
\[
  \mathrm{GL}_{k}(F)\times G_{n-k}(F)
\]
uses `LeviBlocks.leviEquiv` in the direction that extracts the blocks.
`Cuts.singleEquiv` evaluates the dependent family of general linear
blocks at its only index. The inverse transports a single matrix along
the uniqueness equality. Continuity follows coordinate by coordinate.
The smaller group belongs to the same family and uses the same field.

## Scalar coordinate

`singleLevi_scalar` reads the diagonal matrix with exponents given by
the negative cut labels in these coordinates. The labels are \(-1\)
on the first block and zero on the middle block. Injectivity of both
coordinate inclusions ensures that off-diagonal entries stay zero, so
the image is \((tI_k,1)\).

`SelfDualBlocks.diagonal_points` computes a diagonal cocharacter on a
field unit by transporting diagonal matrices through the global sections
isomorphism. Applying this to `Symplectic.label_embedding` gives
`Symplectic.flag_eval` for any set of cuts. `Symplectic.singleLevi_eval`
therefore gives the scalar formula for a Levi point whose underlying
group element is the value of the single-cut cocharacter. The formula
does not assert maximality of the parabolic or of a split central torus.

## Origin

The matrix conventions and the classical Levi factors are those of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§1.1–1.2 pp. 16–17, Appendix A.3 p. 140 and
Appendix C.1 pp. 165–166 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The singleton parametrization and evaluation proofs are internal
consequences of the block descriptions above.
