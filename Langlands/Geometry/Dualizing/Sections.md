# Ordinary sections of dualizing complexes

Fix an algebraically closed field \(K\) of positive characteristic and a
prime \(\ell\) invertible in \(K\). All schemes here are of finite type over
\(K\), with no separation assumption. Let \(D\) be a `Family` as in
`Langlands.Geometry.Dualizing.FiniteTrace`. Write \(a_X:X\to\operatorname{Spec} K\)
for the structure map.

`Family.sections` is the object
\[
C_X=R(a_X)_*\omega_X
\]
in the ambient derived category with condensed
\(\overline{\mathbf Q}_\ell\) coefficients on the point. For finite
\(f:Y\to X\), `traceMap` sends \(C_Y\) to \(C_X\) by the inverse of the
direct image composition isomorphism followed by \(R(a_X)_*t_f\).
For open \(j:U\to X\), `restrictMap` sends \(C_X\) to \(C_U\) by
\(R(a_X)_*r_j\) followed by the composition isomorphism.

`SectionsStatement` assumes `Transitive`, `ClosedAdjunction`, `Restricts`
and `OpenBaseChange`. It asserts the following three conclusions.

* The maps on sections induced by finite traces preserve composition.
* Each `Decomposition` with open \(j:U\to X\) and closed \(i:Z\to X\)
  whose images are complementary has a distinguished triangle
  \[
  C_Z\xrightarrow{\mathrm{traceMap}(i)}C_X
  \xrightarrow{\mathrm{restrictMap}(j)}C_U
  \xrightarrow{\delta} C_Z[1].
  \]
  The connecting arrows can be chosen simultaneously so that finite maps
  on the three schemes commuting with both immersions induce morphisms of
  triangles via `traceMap`. This includes commutation with the shifted map
  on the closed term. No cartesian condition on the closed square or
  reducedness of the closed schemes is required.
* Each \(C_X\) is bounded constructible.

## Origin

This internal geometric lemma formulates localization for the finite trace
and open restriction of the dualizing family. It isolates the use of closed
adjunction and open base change from construction of the family itself.
The complementary images ensure that, in a commuting triple, the inverse
image of the target open is the source open. This accommodates the action
of a finite Frobenius on a decomposition. The degree convention of
`WeilConjectures.TraceFormula.PointTrace` makes the linear dual of
\(\operatorname{Hom}(\mathbf 1[i], C_X)\) the group to compare with
compact supports in degree \(i\) for the application to Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §8.1. That comparison
uses the separate normalization on separated schemes.
