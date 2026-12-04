# Standard genuine intertwiners for the identity and for simple reflections

Let \(\widetilde G\) be the extension of \(\mathrm{GL}_{m+1}(F)\) by a
central cocycle \(\sigma\) with values in \(\mu_n(F)\), \(F\) a
nonarchimedean local field with \((n:F)\ne0\), \(q\) its projection, and
\(P\) a `KPPrincipalSeriesCharacter` with scalar value functions \(S_f\).
For a lift \(g\) of a permutation matrix \(w\), the standard integral of
the module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIntegral`
is \(\int_{\widetilde U_g}S_f(g^{-1}a\,x)\,da\). This module proves, for
the coordinate measure `kpInversionMeasure` (module
`Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates`), that
the standard integral is absolutely convergent and realized by an
intertwiner into the principal series of the Weyl pullback
`P.weylTwist hg` in two cases:

- \(w=1\);
- \(w=s\) a simple reflection, provided the root value of the exponent
  character of \(P\) at the simple root is below one.

These are the rank-zero and rank-one cases of Kazhdan and Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), Proposition I.2.3 and
its proof, pp. 62–64 (PDF pp. 29–31). The proofs here do not compute the
rank-one integral on the cover. They bound it by the positive integral of
the module `Langlands.Group.GL.PositiveIntertwiningSpherical`.

## The covered diagonal torus

- `exists_projection_eq_diagonalUnits`: every element of the covered
  torus lies over a diagonal matrix \(\mathrm{diag}(t)\).
- `permutation_inv_conj_diagonalUnits`:
  \(w^{-1}\mathrm{diag}(t)\,w=\mathrm{diag}(t\circ w)\).
- `kpTorusHalfModulus_of_mem_ker`, `kpTorusHalfModulus_eq_of_projection_eq`:
  the half modulus \(\delta^{1/2}\) (`kpTorusHalfModulus`) depends only
  on the projection.
- `kpTorusHalfModulus_eq_mul`: for \(l\) over \(\mathrm{diag}(t)\) and a
  lift \(g\) of \(w\),
  \[
  \delta^{1/2}(l)=\delta^{1/2}(g^{-1}lg)\prod_{(a,b)}|t_a|/|t_b|,
  \]
  the product over the roots of \(U\cap wU^-w^{-1}\). This is the
  computation of `exponentCharacter_weylTwist` (module
  `Langlands.Covering.KazhdanPatterson.KPAbsoluteTorusCharacter`) for an
  arbitrary diagonal matrix. It uses `upperRootProduct_one_eq_mul` and
  the Library's `upperRootProduct_one_mul_comp`.
- `normalizedAbsUnits_val`: the normalized absolute value of a unit is
  its residue absolute value `BaseChange.residueAbsoluteNNReal`.
- `kpTorusHalfModulus_torusLift_simple`: for an adjacent root \((k,k')\),
  \(k'=k+1\), and \(\pi\) of order one,
  \(\delta^{1/2}\) at a lift of \(\pi^{e_k-e_{k'}}\) is \(q_F^{-1}\).
  Here \(q_F\) is the residue cardinality `residueUnit F`. Applied to a
  lift of \(s=(k\,k')\), the previous identity gives
  \(\delta^{1/2}(l)=\delta^{1/2}(l)^{-1}q_F^{-2}\), because the conjugate
  lies over the inverse matrix.
- `powerAbs_of_mem_ker`, `powerAbs_eq_of_projection_eq`: the \(n\)-th
  power absolute value `powerAbs` depends only on the projection.
- `exponentCharacter_ofAdd`, `rootValue_exponentCharacter_simple`: the
  root value at \((k,k')\) of the exponent character \(\chi_P\) (module
  `Langlands.Group.GL.PositiveIntertwiningSpherical`, `rootValue`) is
  `powerAbs` at a lift of \(\pi^{e_k-e_{k'}}\). Indeed
  \(\chi_P=\delta^{1/2}\cdot\)`powerAbs` on lifts of \(\pi^\lambda\), and
  the factor \(q_F^{k'-k}\) in the root value cancels \(\delta^{1/2}\).

## Lifts of elementary matrices

`kpTransvectionLift σ hn hk c` is the canonical lift
`kpUpperUnipotentLift` of \(1+cE_{kk'}\).

- `projection_kpTransvectionLift`: it lies over \(1+cE_{kk'}\).
- `kpInversionLift_simpleReflection`: it is the inversion-coordinate lift
  of the simple reflection.
- `continuous_kpTransvectionLift`: it depends continuously on \(c\).
- `conj_kpUpperUnipotentLift`: \(x\,s(u)\,x^{-1}=s(q(x)uq(x)^{-1})\)
  whenever the conjugate is upper unipotent. This is the Library's
  `conj_glUpperUnipotentSplitting` (module
  `Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation`).
- `diagonalUnits_inv_conj_transvectionUnit` and
  `inv_mul_kpTransvectionLift_mul`: for \(b\) over \(\mathrm{diag}(t)\),
  \(b^{-1}\,\widetilde{(1+cE_{kk'})}\,b=\widetilde{(1+t_k^{-1}t_{k'}c\,E_{kk'})}\).

`integral_mul_left_scaling`: for an additive Haar measure,
\(\int\varphi(dc)\,dc=|d|^{-1}\int\varphi(c)\,dc\), from the Library's
`BaseChange.map_mul_residueAbsolute`.

## Simple reflections

Let \(g\) lift the simple reflection \(s=(k\,k')\), \(k'=k+1\), and
let \(\mu_F\) be an additive Haar
measure. `simpleScalar` is
\[
J_f(x)=\int_F S_f\bigl(g^{-1}\,\widetilde{(1+cE_{kk'})}\,x\bigr)\,dc .
\]

- `simpleScalar_unipotent_mul`: \(J_f(ux)=J_f(x)\) for \(u\) in the
  lifted upper unipotent group. Write \(u\) over \(v\), and let
  \(c'=v_{kk'}+c\). Then
  \((1+cE_{kk'})\,v=N\,(1+c'E_{kk'})\), where \(N\) is upper unipotent
  with vanishing \((k,k')\) entry, so \(s^{-1}Ns\) is upper unipotent
  (`transvection_conj_entry`,
  `permutation_inv_conj_mem_upperUnipotent_of_entry`). On the cover,
  \(g^{-1}\tilde N g\) lies in the lifted upper unipotent group, which
  fixes \(S_f\). The substitution \(c\mapsto c+v_{kk'}\) preserves
  \(dc\).
- `simpleScalar_torus_mul`: \(J_f(by)=\delta^{1/2}(b)\,\omega^g(b)\,J_f(y)\)
  for \(b\) in the inducing subgroup of the Weyl pullback, where
  \(\omega^g(b)=\omega(g^{-1}bg)\). Moving \(b\) to the left rescales
  \(c\) by \(t_k^{-1}t_{k'}\). Then `scalarValue_mul` at \(g^{-1}bg\) and
  the scaling of \(dc\) by \(|t_k|/|t_{k'}|\) give
  \(\delta^{1/2}(g^{-1}bg)\,|t_k|/|t_{k'}|=\delta^{1/2}(b)\), by
  `kpTorusHalfModulus_eq_mul`.
- `integrable_simpleScalar`: if the root value of \(\chi_P\) at
  \((k,k')\) is below one, the integrand is integrable. By the majorant
  `exists_enorm_scalarValue_le` (module
  `Langlands.Covering.KazhdanPatterson.KPScalarValueBounds`), its
  absolute value is at most \(M\,\Psi_{\chi_P}\) of the projection. The
  integral of that bound is \(M\,I_s\Psi_{\chi_P}(q(x))\), which is
  finite by `intertwining_simpleReflection_spherical` and
  `intertwining_simpleReflection_lt_top`.
- `exists_simple_intertwiner`: the functions \(J_f\) are the scalar
  values of an intertwiner into the principal series of the Weyl
  pullback. This follows from `exists_intertwiner_of_scalar` and
  `exists_scalarValue_eq` (module
  `Langlands.Covering.KazhdanPatterson.KPScalarIntertwiner`). Right
  invariance of \(J_f\) under an open subgroup comes from \(S_f\), and
  linearity uses the integrability above.
- `exists_hasKPIntertwiningIntegral_simple`: this intertwiner realizes
  the standard integral for the coordinate measure. For a simple
  reflection the coordinate space has one coordinate, and
  `MeasurableEquiv.funUnique` identifies the product measure with
  \(\mu_F\).

## The identity

`exists_hasKPIntertwiningIntegral_one`: if \(g\) lifts the identity,
then \(g\) lies over the identity and is central. The identity has no
inversion roots, so the coordinate measure is the image of the point
mass on the one-point coordinate space, and the coordinate lift of that
point is the identity. The standard integral is therefore
\(S_f(g^{-1}x)\). These functions are left invariant under the lifted
upper unipotent group, covariant for the Weyl pullback because
\(g^{-1}bg=b\), and right invariant under an open subgroup. So they are
the scalar values of an intertwiner.
