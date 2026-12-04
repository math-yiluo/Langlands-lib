# Finite interpolation and unramified transport of scalar values

Let \(\widetilde G\) be the extension of \(\mathrm{GL}_r(F)\) by a central
cocycle \(\sigma\) with values in \(\mu_n(F)\), \(F\) a nonarchimedean local
field with \((n:F)\ne0\), with a local splitting \(D\), and let \(P\) be a
`KPPrincipalSeriesCharacter`. A vector \(f\) of the genuine principal
series of \(P\) is determined by its scalar values
\(S_f(x)\) (`KPPrincipalSeriesCharacter.scalarValue`,
`scalarValue_injective`). This module proves two facts about scalar values
used to show that the standard intertwiners depend polynomially on the
unramified parameter.

## Admissibility and finite interpolation

- `finite_torusRepresentation`: the genuine representation of the covered
  torus induced from the character of \(P\) on its maximal commutative
  subgroup is finite dimensional. Its rank is computed by the Library's
  `rank_smoothFunctions_of_isMaximalCommutative`.
- `isAdmissible_torusRepresentation`, `isAdmissible_principalSeries`: hence
  that representation is admissible, and so is the genuine principal series
  of \(P\), by the Library's `isAdmissible_kpNormalizedInduction`
  (admissibility of normalized parabolic induction from an admissible
  representation).
- `scalarValueLinear`, `scalarValueLinear_apply`, `scalarValue_sum`,
  `scalarValue_zero`: \(f\mapsto S_f(x)\) is a linear form.
- `exists_scalarValue_interpolation`: for every open subgroup \(K\) there
  are a finite set \(X\) of points and vectors \(e_x\) such that every
  \(K\)-fixed vector satisfies
  \[
  f=\sum_{x\in X}S_f(x)\,e_x .
  \]
  Proof: the space \(W\) of \(K\)-fixed vectors is finite dimensional by
  admissibility. Among the subspaces \(\bigcap_{x\in X}\ker S_\bullet(x)\)
  of \(W\), for finite \(X\), take a minimal one (Artinian property). By
  minimality every scalar value vanishes on it, so it is zero by
  `scalarValue_injective`. The evaluation map \(W\to\mathbb C^X\) is then
  injective and has a linear left inverse \(L\); put
  \(e_x=L(\delta_x)\).

## The unramified Iwasawa multiplier

Let \(\varpi\) be a uniformizing element and \(z\in(\mathbb C^\times)^{s+1}\).
The multiplier \(\Phi_z\) is `kpUnramifiedMultiplier` (module
`Langlands.Covering.KazhdanPatterson.KPUnramifiedSections`), the Iwasawa
multiplier of the unramified parameter \(z\) pulled back along the
projection.

- `kpIntegralOpenSubgroup` is the preimage of the integral matrices.
  `projection_mem_of_mem_kpIntegralOpenSubgroup` gives the membership of the projected matrix.
- `kpUnramifiedMultiplier_torus_mul`: \(\Phi_z(by)=\nu_z(b)\Phi_z(y)\) for
  \(b\) in the covered diagonal torus, with \(\nu_z\) the unramified torus
  character `kpUnramifiedTorusCharacter`.
- `kpUnramifiedMultiplier_unipotent_mul`: \(\Phi_z(uy)=\Phi_z(y)\) for \(u\)
  in the lifted upper unipotent group `kpWhittakerSubgroup`.
- `kpUnramifiedMultiplier_mul_integral`: \(\Phi_z(yk)=\Phi_z(y)\) for \(k\)
  in `kpIntegralOpenSubgroup`.
- `kpDiagonalUnits_injective`: the diagonal embedding of
  \((F^\times)^m\) is injective.
- `kpTorusCoordinates_torusPermutationConj`: for a lift \(g\) of the
  permutation matrix of \(w\), the torus coordinates of \(g^{-1}bg\) are
  those of \(b\) composed with \(w\).
- `kpUnramifiedTorusCharacter_torusPermutationConj`: hence
  \(\nu_z(g^{-1}bg)=\nu_{z\circ w^{-1}}(b)\).
- `KPPrincipalSeriesCharacter.exists_scalarValue_eq_multiplier_mul`: let
  \(Q\) be a datum and \(S\) a function on the cover that is invariant on
  the left under the lifted upper unipotent group, satisfies
  \[
  S(ay)=\delta^{1/2}(a)\,\chi_Q(a)\,\nu_z(a)\,S(y)
  \]
  for \(a\) in the subgroup of \(Q\), and is right invariant under an open
  subgroup. Then \(S=\Phi_z\cdot S_v\) for a vector \(v\) of the principal
  series of \(Q\). The proof applies the scalar constructor
  `KPPrincipalSeriesCharacter.exists_scalarValue_eq` of the module
  `Langlands.Covering.KazhdanPatterson.KPScalarIntertwiner` to
  \(\Phi_z^{-1}S\),
  whose covariance and invariance follow from the three properties of
  \(\Phi_z\) above.
