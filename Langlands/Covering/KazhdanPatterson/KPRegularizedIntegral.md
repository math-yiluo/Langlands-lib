# Regularized integrals of asymptotically homogeneous functions

The module `Langlands.Covering.KazhdanPatterson.KPRegularizedIntegral` assigns
a value to the integral over a non-archimedean local field \(F\) of a function
that need not be integrable. The function must be locally constant and, far
out, homogeneous under multiplication by \(n\)-th powers. The value is linear
and translation invariant and scales correctly under dilations. When some
\(y\) has \(\kappa(y)\neq|y|^{-n}\) (an admissible scale), it equals the
ordinary integral of every integrable function of this kind; without an
admissible scale the value is \(0\) by definition.

The rank-one intertwining integrals of a Kazhdan–Patterson principal series
have integrands of this kind. These integrals converge only on an open region
of exponents. Kazhdan and Patterson (*Metaplectic forms*, §I.2, pp. 66–67)
define the operators for all exponents in another way. Multiplied by inverse
\(L\)-factors, the operators become polynomial in the unramified parameters, so
they extend from the region of convergence. This module instead regularizes at
a fixed exponent, which needs no family of representations.
The construction is not taken from the source. It rests on one identity: for
an integrable \(\varphi\), \(\int\varphi(y^n c)\,dc=|y|^{-n}\int\varphi\).

## Notation

\(|\cdot|\) is `LocalField.residueNormalizedAbsoluteValue F`, and \(\mu\) is an
additive Haar measure on \(F\). Fix \(n\in\mathbb N\) and a function
\(\kappa:F^\times\to\mathbb C\), the multiplier.

## The class of functions

`IsKPRegularizable n κ φ` says that \(\varphi:F\to\mathbb C\) satisfies two
conditions:

- `uniform`: there is \(\delta>0\) with \(\varphi(c+e)=\varphi(c)\) for all
  \(c\) and all \(|e|\le\delta\);
- `homogeneous`: there is \(R\) with \(\varphi(y^n c)=\kappa(y)\varphi(c)\)
  whenever \(|c|>R\) and \(|y^n c|>R\).

Consequences:

- `IsKPRegularizable.continuous`: such a function is continuous.
- `IsKPRegularizable.eventually_translate`: for \(n\neq0\) and fixed \(b\),
  \(\varphi(c+b)=\varphi(c)\) once \(|c|\) is large. Choose \(y\) with
  \(|b|\le\delta|y|^n\), using powers of the inverse uniformizer
  (`exists_unit_pow_residueAbs_ge`). Write \(c=y^nc_0\) and \(b=y^nb_0\).
  Then \(\varphi(c+b)=\kappa(y)\varphi(c_0+b_0)=\kappa(y)\varphi(c_0)=\varphi(c)\).
  The ultrametric inequality keeps \(|c_0+b_0|=|c_0|\)
  (`residueAbs_add_eq_of_lt`).
- `IsKPRegularizable.add`, `const_mul`, `comp_mul` (\(\varphi(d\,\cdot)\) for
  \(d\neq0\)) and `comp_add` (\(\varphi(\cdot+b)\) for \(n\neq0\)): the class
  is closed under these operations, with the same multiplier.

## Scale differences

`kpScaleDifference n κ y φ` is \(c\mapsto\varphi(y^nc)-\kappa(y)\varphi(c)\),
and `kpScaleFactor n κ y` is \(|y|^{-n}-\kappa(y)\).

- `IsKPRegularizable.hasCompactSupport_scaleDifference` and
  `integrable_scaleDifference`: for a function in the class, every scale
  difference has compact support and is integrable.
- `integral_kpScaleDifference`: for an integrable \(\psi\), the integral of the
  scale difference of \(\psi\) is `kpScaleFactor n κ y` times \(\int\psi\).
  This follows from the Haar scaling rule `integral_comp_mul_left_abs`,
  \(\int\psi(dc)\,dc=|d|^{-1}\int\psi\), which comes from
  `BaseChange.map_mul_residueAbsolute`.
- `kpScaleDifference_comm`: scale differences for two parameters commute.

## The regularized integral

`kpRegularizedIntegral μ n κ φ` is
\[
  (|y|^{-n}-\kappa(y))^{-1}\int_F\bigl(\varphi(y^nc)-\kappa(y)\varphi(c)\bigr)\,d\mu(c)
\]
for a chosen \(y\) with \(|y|^{-n}\neq\kappa(y)\). It is \(0\) when no such
\(y\) exists (`kpRegularizedIntegral_of_forall`).

- `kpRegularizedIntegral_eq`: for \(\varphi\) in the class, any admissible
  \(y\) gives the same value. Apply `integral_kpScaleDifference` to the scale
  difference for one parameter and use `kpScaleDifference_comm`. This yields
  \((|y|^{-n}-\kappa(y))\int D_{y'}\varphi=(|y'|^{-n}-\kappa(y'))\int D_y\varphi\).
- `kpRegularizedIntegral_eq_integral`: if \(\varphi\) is also integrable and an
  admissible \(y\) exists, the regularized integral is \(\int\varphi\,d\mu\).
- `kpRegularizedIntegral_add`, `kpRegularizedIntegral_const_mul`: linearity on
  the class.
- `kpRegularizedIntegral_comp_mul`: replacing \(\varphi\) by \(\varphi(d\,\cdot)\)
  multiplies the value by \(|d|^{-1}\).
- `kpRegularizedIntegral_comp_add`: for \(n\neq0\), replacing \(\varphi\) by
  \(\varphi(\cdot+b)\) does not change the value.

The proof of translation invariance uses two facts. First, the translation
difference \(\varphi(\cdot+b)-\varphi\) agrees with that of the truncation
\(\mathbf 1_{\{|x|\le R\}}\varphi\) once \(R\ge|b|\) is large
(`IsKPRegularizable.exists_translate_sub_eq_indicator`). Since the ball is
stable under translation by \(b\), this difference has integral zero
(`IsKPRegularizable.integral_translate_sub`). Second, with \(b'=y^{-n}b\), the
scale difference of \(\varphi(\cdot+b)\) is
\[
  (D_y\varphi)(c+b')+\kappa(y)\bigl[(\varphi(c+b')-\varphi(c))-(\varphi(c+b)-\varphi(c))\bigr].
\]
Its integral is therefore \(\int D_y\varphi\).
