# Compact support descent for finite étale covers

The comparison of lattices in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §8.1, pp. 139–140, leads to finite étale covers with a group of
geometric translations. `CoverDescentStatement` isolates the descent
calculation for such covers. It is a derived statement and this module gives
no proof or construction of compact supports.

Fix a finite field \(k\) and a prime \(\ell\) invertible in \(k\). For
`D : CompactExtension ℓ k`, `D.EtalePullback` supplies linear maps on its
graded groups for finite étale surjections of finite type \(k\)-schemes.
These maps intertwine model Frobenius and are natural for commuting squares
with geometric automorphisms on source and target. Two hypotheses describe
their relation to compact supports.

* `EtalePullback.AgreesOnSeparated` compares each such map on separated
  schemes with `geometricCompactMap`, using linear equivalences in each
  degree. The comparison on the source scheme also respects every geometric
  automorphism.
* `EtalePullback.HasLocalization` asks for long exact rows for a separated
  open and its reduced closed complement and for their inverse images.
  All pullback squares of the rows commute, including the ones involving
  the boundary. The row upstairs is equivariant for compatible triples of
  geometric automorphisms.

For \(r:Y\to X\) as above let a finite group \(\Gamma\) act by
automorphisms \(\rho_a\) of \(Y_{\bar k}\) over \(X_{\bar k}\), with
\(\rho_{ab}=\rho_b\circ\rho_a\). The condition `ProEtale.IsGaloisAction`
says that any two maps from a test scheme lying over the same map to
\(X_{\bar k}\) differ Zariski locally by such a transformation. No
freeness or definition over \(k\) of the individual transformations is
required. The conclusion in degree \(i\) is injectivity of \(r^*\) and
\[
  \operatorname{im}(r^*) =
  \{v\in D.H(Y,i)\mid \rho_a^*v=v\text{ for all }a\in\Gamma\}.
\]
The hypotheses are designed for induction on \(X\). The geometric action
restricts to each pulled-back piece and the two rows have the form used in
`Langlands.LinearAlgebra.InvariantsLocalizationStatement`.
