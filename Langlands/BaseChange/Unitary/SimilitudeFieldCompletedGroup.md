# Extended unitary similitudes in completed coordinates

Let \(F\) be a nonarchimedean local field of characteristic zero, \(\breve{\mathcal O}\) the
completed maximal unramified integers `Integers F`, \(\breve F\) its fraction field and
\(\varphi\) the arithmetic Frobenius of \(\breve F\) (`fractionArithmeticFrobenius F`). Let
\(D\) be an `UnramifiedSimilitudeDatum F n` with cyclic unramified étale algebra \(L\) of degree
\(d\) (`D.degree`), extended coefficient algebra \(M_L\) with coefficient conjugation
\(y\mapsto\bar y\), and extended similitude group \(G_L\) (`D.upper.G`): pairs \((g,\nu)\) of an
invertible \(n\times n\) matrix over \(M_L\) and \(\nu\in L^\times\) with
\(g\,g^{*}=\nu\), where \(g^{*}\) is the adjoint for the antidiagonal Hermitian form. Let \(P\) be
a `FieldCompletedCoordinates D` (module
`Langlands.BaseChange.Unitary.SimilitudeFieldCompletedCoordinates`): ring maps
\(\Psi_0,\dots,\Psi_k:M_L\to\breve F\) with \((k+1)f=d\), cycled by the \(j\)-th power of the
action of the generator of \(\operatorname{Gal}(L/F)\), with \(\Psi_k(\sigma^j y)=\varphi(\Psi_0(\bar y))\),
jointly injective together with \(y\mapsto\Psi_r(\bar y)\), and describing by descent the pairs
fixed by the \(f\)-th iterate of \((a,b)\mapsto(\varphi b,\varphi a)\).

In R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60
(1986), §1, printed pp. 240–244 (`kottwitz-1986-base-change-unit-elements`), the group over
\(F\) and the group over the unramified extension are realised as fixed points of powers of a
Frobenius on a group over \(\breve F\). This file does this for \(G_L\). The ambient group is
\(A=\bigl(\mathrm{GL}_n(\breve F)\times\breve F^\times\bigr)^{k+1}\) (`Fin (P.k + 1) →
CompletedSimilitudeAmbient F n`). On it acts the shifted Frobenius \(\sigma_A\)
(`cyclicShiftAut σ₀ P.k`), which shifts the coordinates and applies \(\sigma_0\) to the wrapped
coordinate. Here \(\sigma_0\) is the Frobenius of the unitary similitude group of the
antidiagonal form in split form:
\[
\sigma_0(G,N)=\bigl(\varphi(N)\,J\,\varphi(G)^{-\mathsf T}J^{-1},\ \varphi(N)\bigr),
\]
with \(J\) the antidiagonal permutation matrix.

## Statements

Matrix algebra over a commutative ring \(R\):

- `revTranspose A`: the transpose across the antidiagonal, \(A^\tau_{ij}=A_{\bar j\,\bar i}\)
  with \(\bar i=n-1-i\) (`Fin.rev`). Lemmas: `revTranspose_apply`,
  `revTranspose_revTranspose` (involutive), `revTranspose_mul` (\((AB)^\tau=B^\tau A^\tau\)),
  `revTranspose_one`, `revTranspose_smul`, `revTranspose_mapMatrix` (commutes with entrywise
  ring maps); `mapMatrix_smul`: \(f(cA)=f(c)f(A)\) entrywise.
- `antidiagonalMatrix` \(J\), `antidiagonalMatrix_mul`, `mul_antidiagonalMatrix` (row and column
  reversal), `antidiagonalMatrix_mul_self` (\(J^2=1\)), `antidiagonalMatrix_mul_transpose_mul`
  (\(JA^{\mathsf T}J=A^\tau\)), `mapMatrix_antidiagonalMatrix`; `antidiagonalUnit R n`, the
  unit \(J\) with inverse \(J\).
- `scalar_val_mul`: the scalar unit \(u\) times \(A\) is \(u\,A\).
- `conj_antidiagonalUnit_inverseTranspose_val`: \(J\,(g^{-1})^{\mathsf T}J^{-1}=(g^{-1})^\tau\).

The Frobenius \(\sigma_0\):

- `antidiagonalSimilitudeFrobenius F n`: \(\sigma_0\), i.e. `completedSimilitudeFrobenius F n`
  for the antidiagonal unit; `completedGLIntegralMap_antidiagonalUnit`: the antidiagonal unit
  over \(\breve{\mathcal O}\) maps to the one over \(\breve F\).
- `antidiagonalSimilitudeFrobenius_fst`: the matrix of \(\sigma_0(G,N)\) is
  \(\varphi(N)\,\bigl(\varphi(G^{-1})\bigr)^\tau\); `antidiagonalSimilitudeFrobenius_snd`: its
  unit is \(\varphi(N)\); `antidiagonalSimilitudeFrobenius_pow_snd`: the unit of
  \(\sigma_0^m(G,N)\) is \(\varphi^m(N)\).
- `similitudePair F n (G, N)`: the pair of matrices \((G,\ N\,(G^{-1})^\tau)\); the second
  matrix is what the similitude relation predicts for the conjugate of \(G\).
  `similitudePair_mul` and `similitudePair_one`: the map is multiplicative in each entry.
  `similitudePair_relation`: \(X_1X_2^\tau=N\) and \(X_2X_1^\tau=N\) for
  \((X_1,X_2)\) the pair of \((G,N)\).
- `similitudePair_antidiagonalSimilitudeFrobenius`: the pair of \(\sigma_0(x)\) is
  \((\varphi(X_2),\varphi(X_1))\) for \((X_1,X_2)\) the pair of \(x\), applying \(\varphi\)
  entrywise. `pairFrobenius_iterate_similitudePair`: the \(m\)-th iterate of
  \((a,b)\mapsto(\varphi b,\varphi a)\) (`pairFrobenius F`) on the \((i,l)\) entries of the
  pair of \(x\) gives the \((i,l)\) entries of the pair of \(\sigma_0^m(x)\).
  `pairFrobenius_iterate_diag`: the iterate takes \((a,a)\) to
  \((\varphi^m a,\varphi^m a)\). `pairFrobenius_iterate_units_fixed`: if
  \(\sigma_0^m(G,N)=(G,N)\), the iterate fixes \((N,N)\).

Similitude models (`SimilitudeModel`), in coefficient coordinates (matrices over the
coefficient algebra):

- `matrixCoordinates_symm_adjoint`: the adjoint is \(X\mapsto(\bar X)^\tau\), with
  \(\bar X\) the entrywise conjugate.
- `matrixCoordinates_symm_algebraMap`: the scalar \(s\) is \(s\cdot 1\).
- `coefficientConjugation_matrixUnit`: for a similitude \(g\) with multiplier \(\nu\),
  \(\bar g=\nu\,(g^{-1})^\tau\).

The datum \(D\):

- `action_pow_multiplier`: the multiplier of \(\sigma^m(g)\) is \(\sigma^m\) of the multiplier.
- `entry_action_pow`: the \((i,l)\) entry of the matrix of \(\sigma^m(g)\) is \(\sigma^m\) of
  that of \(g\).
- `conj_mapMatrix_conj`: entrywise conjugation of matrices over \(M_L\) is involutive.

The coordinates \(P\):

- `matrixCoord r`: \(\Psi_r\) applied entrywise to the matrix algebra over \(M_L\).
- `matrixPair r`: the ring map \(X\mapsto\bigl(\Psi_r(X),\Psi_r(\bar X)\bigr)\) on matrices
  over \(M_L\); `matrixPair_injective`: these maps for all \(r\) are jointly injective.
  `matrixPair_mul_revTranspose`: the image of \(X\bar X^\tau\) is
  \((Y_1Y_2^\tau,\,Y_2Y_1^\tau)\) for \((Y_1,Y_2)\) the image of \(X\).
  `matrixPair_scalar_smul_one`: the image of \(s\cdot1\), \(s\in L\), is
  \((\Psi_r(s)\cdot1,\Psi_r(s)\cdot1)\).
- `groupMap`: the homomorphism \(G_L\to A\),
  \((g,\nu)\mapsto\bigl(\Psi_r(g),\Psi_r(\nu)\bigr)_{r}\); `groupMap_snd_val` computes the unit
  coordinates.
- `matrixPair_matrixUnit`: `matrixPair r` of the matrix of \(g\) is the similitude pair of the
  \(r\)-th coordinate of `groupMap g`.
- `groupMap_action_pow`: `groupMap` intertwines \(\sigma^j\) on \(G_L\) with \(\sigma_A\);
  `groupMap_action_pow_mul`: \(\sigma^{jm}\) with \(\sigma_A^m\).
- `groupMap_fixed`: the image of `groupMap` is fixed by \(\sigma_A^d\).
- `scalar_eq_of_coord`: elements of \(L\) with the same coordinates are equal.
- `groupMap_injective`: `groupMap` is injective.
- `exists_matrix_of_fixed` and `exists_scalar_of_fixed`: if every coordinate of
  \(x\in A\) is fixed by \(\sigma_0^f\), there is a matrix over \(M_L\) whose `matrixPair r` is
  the similitude pair of the \(r\)-th coordinate of \(x\) for all \(r\), and an \(s\in L\)
  whose coordinates are the unit coordinates of \(x\).
- `exists_groupMap_eq`: such an \(x\) is `groupMap g` for some \(g\in G_L\).
- `fixed_iff_forall`: \(\sigma_A^d x=x\) exactly when every coordinate of \(x\) is fixed by
  \(\sigma_0^f\).
- `mem_range_groupMap_iff`: for \(n>0\), the image of `groupMap` is exactly the set of points
  of \(A\) fixed by \(\sigma_A^d\).

## Proofs

The antidiagonal transpose identities are entrywise computations;
`revTranspose_mul` reindexes the matrix-product sum by \(i\mapsto\bar i\) (`Fin.revPerm`).
`antidiagonalSimilitudeFrobenius_fst` unfolds \(\sigma_0\) (`hermitianSimilitudeAut`,
`scalarTwistAut_apply`), first replacing the image of the integral antidiagonal unit by the
antidiagonal unit over \(\breve F\), and applies
`conj_antidiagonalUnit_inverseTranspose_val` and `scalar_val_mul`.

For `similitudePair_antidiagonalSimilitudeFrobenius`, the first entry is
`antidiagonalSimilitudeFrobenius_fst`. For the second, the inverse of the matrix of
\(\sigma_0(G,N)\) is \(\varphi(N)^{-1}\varphi(G)^\tau\), checked by multiplying with
`antidiagonalSimilitudeFrobenius_fst`; hence the second entry of the pair of
\(\sigma_0(G,N)\) is \(\varphi(N)\varphi(N)^{-1}\varphi(G)=\varphi(G)\).
`pairFrobenius_iterate_similitudePair` follows by induction on \(m\).
`similitudePair_mul` uses \((GG')^{-1}=G'^{-1}G^{-1}\) and `revTranspose_mul`.
`similitudePair_relation` uses \((N(G^{-1})^\tau)^\tau=NG^{-1}\).

`matrixCoordinates_symm_adjoint` is the entrywise formula for the adjoint
(`adjoint_apply`, private in `Langlands.BaseChange.Unitary.SimilitudeSatake`, opened with
`open private`). For `coefficientConjugation_matrixUnit`, the similitude relation
\(g\,g^*=\nu\) reads \(X\bar X^\tau=\nu\cdot1\) for the matrix \(X\) of \(g\); multiplying on
the left by \(X^{-1}\) gives \(\bar X^\tau=\nu X^{-1}\), and applying \(\tau\) gives
\(\bar X=\nu (X^{-1})^\tau\).

`groupMap_action_pow` compares coordinates. For \(r<k\), the \(r\)-th coordinate of
\(\sigma^j g\) is the \((r+1)\)-th coordinate of \(g\) by `coord_shift`, for the matrix entries
(`entry_action_pow`) and for the multiplier (`action_pow_multiplier`,
`coefficientAction_pow_scalar`); this matches `cyclicShiftAut_castSucc`. For \(r=k\),
`coord_wrap` gives \(\varphi\) applied to \(\Psi_0\) of the conjugate. For the multiplier the
conjugate is the multiplier itself (`upper_conj_scalar`), matching
`antidiagonalSimilitudeFrobenius_snd`. For the matrix, the conjugate of \(g\) has
\(\Psi_0\)-coordinates the second entry of the similitude pair of the \(0\)-th coordinate of
`groupMap g` (`matrixPair_matrixUnit`, from `coefficientConjugation_matrixUnit`). This
matches `similitudePair_antidiagonalSimilitudeFrobenius` and `cyclicShiftAut_last`. Iterating
gives `groupMap_action_pow_mul`. With \(m=d\), \(\sigma^{jd}=(\sigma^d)^j=1\)
(`action_period`), which gives `groupMap_fixed`.

`groupMap_injective`: equal images give equal similitude pairs in every coordinate, hence
equal `matrixPair r` of the matrices (`matrixPair_matrixUnit`), hence equal matrices; the
multipliers have equal coordinates, and `scalar_eq_of_coord` (injectivity of the scalars and
`pairMap_injective`, since scalars are fixed by conjugation) identifies them.

`exists_groupMap_eq`: by `pairFrobenius_iterate_similitudePair`, the entries of the similitude
pairs of the coordinates of \(x\) satisfy the hypothesis of the descent clause of \(P\).
Choosing descended entries gives a matrix \(X\) over \(M_L\) whose `matrixPair r` are these
pairs (`exists_matrix_of_fixed`). In the same way \(x^{-1}\) gives a matrix \(X'\). The unit
coordinates \((N_r,N_r)\) descend, by `pairFrobenius_iterate_units_fixed`, to some \(y\in M_L\)
with \(\bar y\) having the same coordinates, so \(\bar y=y\) by `pairMap_injective`, and
\(y\) is a scalar \(s\in L\) (`fixedCoefficients`) (`exists_scalar_of_fixed`); \(x^{-1}\) gives
\(t\in L\). Comparing coordinates with `matrixPair_injective` and `scalar_eq_of_coord`,
\(XX'=X'X=1\) by `similitudePair_mul` and `similitudePair_one`, and \(st=1\). The similitude
relation \(X\bar X^\tau=s\cdot1\) holds since both sides have coordinates
\((N_r\cdot1,N_r\cdot1)\) (`matrixPair_mul_revTranspose`, `similitudePair_relation`,
`matrixPair_scalar_smul_one`). In matrix coordinates this is the defining relation of
\(G_L\) (`matrixCoordinates_symm_adjoint`, `matrixCoordinates_symm_algebraMap`). The resulting
similitude has image \(x\).

`fixed_iff_forall` rewrites \(d=(k+1)f\) (`degree_eq`) and uses `cyclicShiftAut_pow_mul`:
\(\sigma_A^{(k+1)f}\) applies \(\sigma_0^f\) in every coordinate. Together with
`groupMap_fixed` and `exists_groupMap_eq` this gives `mem_range_groupMap_iff`.
