# Moderate growth of automorphic forms with a positive real central character

Lean module: `Langlands.Shimura.PEL.HarrisAutomorphicCharacterGrowth`.

Let `D` be central simple unitary data with Harris signature charts `C` (general `Φ`) and let
\(\chi_0\) be a character of the positive real scalars `KottwitzReal.positiveRealScalars`. The
main result, `hasModerateGrowthFunction_automorphicCharacterForm`, says that for a division
algebra `A` (`D.IsDivision`), every form \(\varphi\) in
`D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀`, viewed as the function
\(f(g)=\varphi(\Psi g)\) on the adelic points of `D.rationalGroupScheme`
(\(\Psi=\)`D.adelicPointsContinuousEquiv`), has moderate growth in the sense of
`HasModerateGrowthFunction`: for every closed matrix embedding \(\rho\) of size \(N>0\) there are
\(C>0\) and \(r\) with \(\lVert f(g)\rVert\le C\,\lVert g\rVert_\rho^{\,r}\), where
\(\lVert g\rVert_\rho\) is `RepresentationGrowth.adelicSourceNorm`. It assumes that the group
scheme is connected reductive and affine.

For a division algebra the norm-one adelic points have compact quotient by the rational points,
so the growth of \(f\) comes only from the central character; the proof below makes this
precise.

## Auxiliary results

- `exists_norm_positiveRealCharacter_eq`: a continuous character \(\chi_0\) of the positive
  reals has \(\lVert\chi_0(a)\rVert=\exp(\kappa\log a)\) for a real \(\kappa\). The function
  \(t\mapsto\log\lVert\chi_0(e^t)\rVert\) is a continuous additive map \(\mathbb R\to\mathbb R\),
  hence linear (`map_real_smul`).
- `continuous_positiveRealCharacter`: the character of a nonzero form \(\varphi\) is continuous,
  since \(\chi_0(a)=\varphi(p_1\cdot a,p_2)/\varphi(p)\) for a point \(p\) with
  \(\varphi(p)\neq0\) (`automorphicPositiveRealScalar_apply`, `continuous_automorphicForm`,
  `KottwitzReal.continuous_scalarPoint`).
- `adelicPointsContinuousEquiv_of_central`: a central adelic point \(z\) of the group scheme with
  trivial finite component is carried by \(\Psi\) to \((z_\infty,1)\), with \(z_\infty\) central in
  \(GG(\mathbb R)\).
- `sqrt_characterNorm_rationalMultiplier`: the square root of the adelic norm of the multiplier
  at \(\Psi^{-1}(g,1)\) is the positive scale \(\sqrt{|\nu(g)|}\) of \(g\in GG(\mathbb R)\)
  (`KottwitzReal.scale`); this is `clozelMultiplierNormOnPoints_real` with exponent one.

## Proof of moderate growth

If \(\varphi=0\) there is nothing to prove; otherwise write
\(\lVert\chi_0(a)\rVert=\exp(\kappa\log a)\).

1. **Decomposition.** By `RepresentationGrowth.centralNormOneHeightFactorStatement`, every adelic
   point is \(g=z g_1\) with \(z\) central with trivial finite component and \(g_1\) in the
   norm-one subgroup `AdelicGroupPoints.normOneSubgroup`. Then \(\Psi z=(z_\infty,1)\) with
   \(z_\infty\) central in \(GG(\mathbb R)\), hence in \(K_\infty\)
   (`archimedeanCentralizer_eq_centralizer`). Write
   \(z_\infty=\mathrm{scalarPoint}(s)\,k_0\) with \(s=\mathrm{scale}(z_\infty)\) and
   \(k_0=\mathrm{normalized}(z_\infty)\), which lies in the compact group
   `KottwitzReal.harrisCompactFactor D C` (`normalized_mem_harrisCompactFactor`,
   `compactSpace_harrisCompactFactor`). Since \(z_\infty\) and the scalar points are central,
   \(\varphi(\Psi g)=\chi_0(s)\,\varphi\bigl(\Psi(g_1)\,(k_0,1)\bigr)\).
2. **The bounded factor.** By `hasCompactNormOneRationalCover` there are a compact set \(\Omega\)
   of norm-one points and, for \(g_1\), a rational point \(q\) with \(q g_1\in\Omega\). By left
   invariance under rational points, \(\varphi(\Psi(g_1)(k_0,1))=\varphi(\Psi(q g_1)(k_0,1))\),
   a value of the continuous function \((\omega,k)\mapsto\varphi(\Psi(\omega\,\Psi^{-1}(k,1)))\)
   on the compact set \(\Omega\times\) `harrisCompactFactor D C`; so it is bounded by a constant
   \(M\).
3. **The central character.** Let \(m\) be the adelic norm of the multiplier at \(g\)
   (`AdelicGroupPoints.characterNorm` of `D.rationalMultiplier`). Since \(g_1\) has norm one,
   \(m\) is also the norm at \(z=\Psi^{-1}(z_\infty,1)\), so \(s=\sqrt m\) by
   `sqrt_characterNorm_rationalMultiplier`. By `RepresentationGrowth.exists_characterNorm_le`,
   \(m\) and \(m^{-1}\) are at most \(B=C_1 H(g)^{e_1}\), where \(H\) is the adelic height,
   \(H\ge1\) (`one_le_adelicHeight`). Hence \(|\log m|\le\log B\) and
   \(\lVert\chi_0(s)\rVert=\exp(\kappa\log m/2)\le B^{|\kappa|/2}\). Finally
   \(H=c_0\lVert g\rVert_\rho\) with \(c_0>0\) (`adelicHeight_eq_scalar_mul_sourceNorm`), so
   \(\lVert\chi_0(s)\rVert\le C_1^{|\kappa|/2}c_0^{\,e_1|\kappa|/2}\lVert g\rVert_\rho^{\,e_1|\kappa|/2}\).

Together, \(\lVert f(g)\rVert\le \max(M,1)\,C_1^{|\kappa|/2}c_0^{\,e_1|\kappa|/2}\,
\lVert g\rVert_\rho^{\,e_1|\kappa|/2}\).
