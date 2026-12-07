# The elliptic identity germ on inner forms from Euler–Poincaré functions

`InnerFormEllipticGermIdentityReductionStatement` is the implication

  `LieAlgebraEulerPoincareFunctionStatement → InnerFormEllipticGermIdentityStatement`,

and `innerFormEllipticGermIdentityReduction` proves it. So the comparison of the values at zero
of elliptically matching tests on `M_n(F)` and `M_m(D)` (Rogawski 1983, Lemma 3.3, printed
p. 177, on the Lie algebra) follows from the existence of Euler–Poincaré functions on the Lie
algebras of the inner forms of `GL_n`, as stated in
`Langlands.HarmonicAnalysis.EulerPoincare.LieAlgebraFunctionStatement`.

## Helper results

- `minpoly_smul_eq_scaleRoots`: for an element `b` of a finite field extension `T/F` and
  `s ≠ 0`, the minimal polynomial of `s b` is `(minpoly F b).scaleRoots s`, the polynomial whose
  `i`-th coefficient is `s^{deg - i}` times that of `minpoly F b`. The scaled polynomial is monic
  and has `s b` as a root (`scaleRoots_aeval_smul`), so the minimal polynomial of `s b` divides
  it. Scaling back by `s⁻¹` shows that the minimal polynomial of `b` divides a polynomial of the
  degree of the minimal polynomial of `s b`. So the two monic polynomials have the same degree and
  are equal.
- `eventually_minpoly_coeff_mem_integer`: if `|t| < 1`, then for all large `k` the minimal
  polynomial of `t^{2k} b` has coefficients in `𝒪[F]`. By the previous lemma its coefficients
  below the top are those of `minpoly F b` times positive powers of `t^{2k}`, so their norms are
  at most `|c_i| |t|^{2k}`, which tends to `0`. The top coefficient is `1`. Norm at most one is
  membership in `𝒪[F]`, through `Valued.toNormedField.norm_le_one_iff` for the norm of
  `LocalGalois.localNormedField`.

## Proof of the reduction

Fix the data of `InnerFormEllipticGermIdentityStatement`: `A ≅ M_n(F)`, `B ≅ M_m(D)` of reduced
degree `n`, the torus `T` with `X = i_A(a)`, `Y = i_B(b)`, the scalar `t` with `|t| < 1`, the
character `ψ`, the measures, and tests `f_A`, `f_B` whose dilated orbital integrals agree along
the ray.

1. `n` and `m` are positive, since a nontrivial algebra is not isomorphic to `0 × 0` matrices,
   and `reducedDegree F A = n` because `dim_F A = n²`.
2. `LieAlgebraEulerPoincareFunctionStatement` for `F`, `ψ` and `n` gives `K ≠ 0` and functions
   `g_A` on `A` (with `m = n`, `D = F`) and `g_B` on `B` with `g_A(0) = (-1)^{n-1} K`,
   `g_B(0) = (-1)^{m-1} K`. Let `V = ellipticTorusCentralVolume F T μT`.
3. For large `k`, `t^{2k} a` and `t^{2k} b` are integral (step above), so the orbital integrals of
   `g_A(t^{2k} ·)` at `X` and of `g_B(t^{2k} ·)` at `Y` times `V` equal `1`. In particular
   `V ≠ 0`, and both ray integrals are eventually `V⁻¹`.
4. `exists_rayGermConstant` (module `RayGermConstant`) gives constants `b_X`, `b_Y` for the two
   rays. By `coeff_zero_eq_of_eventually_eval_eq_const` applied to `g_A` and `g_B`,
   `b_X g_A(0) = V⁻¹ = b_Y g_B(0)`. Hence `b_X ≠ 0` and
   `b_Y = b_X (-1)^{n-1} (-1)^{m-1}`.
5. For `f_A`, `f_B`, the two germ polynomials agree at `a^{-k}` for all large `k`, where `a < 1`
   is the Haar modulus of `t` (`distribHaarChar_lt_one_of_norm_lt_one`). So they are equal by
   `germDilationPolynomial_eq_of_eventually_eval_eq`, and their constant coefficients give
   `b_X f_A(0) = b_Y f_B(0)`.
6. Dividing by `b_X` gives `f_A(0) = (-1)^{n-1} (-1)^{m-1} f_B(0) = (-1)^{n-m} f_B(0)`.

## Origin

In Rogawski, *Representations of GL(n) and division algebras over a p-adic field*, Duke Math.
J. 50 (1983), Lemma 3.3 (printed p. 177) is deduced from Theorem 2.2 (printed p. 171: on an
elliptic torus the identity germ is the sign of the semisimple rank over the Steinberg formal
degree) and Lemma 3.2 (printed p. 177: the Steinberg formal degrees of the inner forms are
equal). The reduction here replaces those two inputs by Euler–Poincaré functions on the Lie
algebra: their elliptic orbital integrals are the same on both sides and their values at zero
differ by `(-1)^{n-m}`. The comparison of constant coefficients along a dilation ray replaces the
germ expansion at the identity of the group (Clozel, *The fundamental lemma for stable base
change*, Duke Math. J. 61 (1990), §7, equations (7.4)–(7.5), printed p. 299). The route is
described in the note `notes/harmonic-analysis/inner-form-identity-germ-euler-poincare.md`.
