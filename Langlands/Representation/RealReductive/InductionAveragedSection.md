# Smooth sections obtained by averaging over the inducing subgroup

Let $P$ be a parabolic pair with inducing subgroup $S=Z_G(A)N$ (`P.inducingSubgroup`), $\sigma$
a Hilbert representation of the zero Levi and $\nu$ a complex exponent. Write
$\rho_\nu(s)=e^{(\nu+\rho)(H(s))}\sigma(m(s))$ for `P.inducingRep σ ν`, where
$s\mapsto m(s)$ is `P.zeroLeviPart ∘ P.inducingLevi` and $H$ is `P.splitCoord ∘ P.inducingLevi`.
Write $\iota(g)\in\mathbb A$ for the image of $g$ under `R.toUnits`. For a smooth bump
function $\varphi\colon\mathbb A\to\mathbb R$ whose closed support is compact and consists of
units, a vector $v$, and any measure $\mu$ on $S$, the module defines the function $F$ by

$$F(g)=\texttt{averagedSection}\ P\ \sigma\ \nu\ \mu\ \varphi\ v\ (g)
  =\int_S \varphi\bigl(\iota(g)\,\iota(s)\bigr)\,\rho_\nu(s)v\;d\mu(s).$$

This is the familiar construction of sections of an induced representation by averaging a
compactly supported function over the inducing subgroup. It is the kernel integral of
`ProperKernelSmoothing` for the inclusion $S\hookrightarrow G$ and the kernel
$\Theta(a,b)=\varphi(ab)$.

## Support and continuity of the inducing orbits

- `isSmoothingKernel_averaged`: $\Theta(a,b)=\varphi(ab)$ is a smoothing kernel for $\iota$.
  The preimage of $\operatorname{tsupport}\varphi$ under $\iota$ is compact by
  `R.isCompact_preimage_coe_toUnits`. `isCompact_preimage_inducingSubgroup`: $S$ is closed,
  so the inclusion pulls compact sets back to compact sets.
- `continuous_inducingCoeff` and `continuous_inducingRep_apply_const`: $s\mapsto\rho_\nu(s)w$
  is continuous.
- `exists_of_averagedSection_ne_zero` shows that if $F(g)\neq0$, then
  $\iota(gs)\in\operatorname{tsupport}\varphi$ for some $s\in S$. Otherwise the integrand
  vanishes identically.
- `exists_continuous_smooth_family`: for a smooth vector $w$, the orbit $s\mapsto\rho_\nu(s)w$
  is the underlying vector of a continuous family $s\mapsto e^{(\nu+\rho)(H(s))}\,m(s)\cdot w$
  in `HilbertSmooth P.zeroLevi σ`, by `HilbertSmooth.continuous_action`.
- `continuous_weight` and `hasCompactSupport_weight`: the weight $s\mapsto\varphi(\iota(g)\iota(s))$
  is continuous with compact support. Its support lies in the preimage under the inclusion of
  $g^{-1}\iota^{-1}(\operatorname{tsupport}\varphi)$.
- `continuous_apply_inducingRep` gives continuity of $s\mapsto\ell(\rho_\nu(s)v)$ for a
  smooth vector $v$ and a linear functional $\ell$ continuous on smooth vectors. By
  `HilbertSmooth.exists_factor` this scalar function is a continuous linear functional of
  finitely many word derivatives of a continuous family.

## Properties of the average

For all results in this section, equip $G$ with its Borel $\sigma$-algebra and assume
that $\mu$ is finite on compact subsets of $S$. Covariance and membership in the induced
representation also require $\mu$ to be left invariant.

- `integrable_averaged` proves that $s\mapsto\varphi(\iota(g)\iota(s))f(s)$ is integrable
  for continuous $f$ with values in a real normed space.
- `averagedSection_mul` gives the covariance law $F(gs')=\rho_\nu(s')^{-1}F(g)$.
  Substitute $s\mapsto s'^{-1}s$ and use left invariance and the representation law to
  move the continuous linear operator $\rho_\nu(s')^{-1}$ outside the integral.
- `isSmoothAlong_averagedSection` proves that $F$ is smooth along the one-parameter
  subgroups $t\mapsto\exp(tX)$ by `isSmoothAlong_properKernelIntegral`.
- `averagedSection_mem` combines covariance and smoothness via
  `mem_normalizedInductionSmooth_of_covariant` to place $F$ in `P.normalizedInductionSmooth σ ν`.

For the last two results, assume in addition that $\sigma$ is unitary, $v$ is smooth
and $\ell$ is a linear functional on the Hilbert space whose restriction to smooth
vectors is continuous in their Fréchet topology. Both results allow arbitrary measures
finite on compact sets. The functional need not be continuous in the Hilbert norm.

- `apply_averagedSection` applies `HilbertSmooth.integral_comm` to the family from
  `exists_continuous_smooth_family` to obtain
  $$\ell(F(g))=\int_S\varphi(\iota(g)\iota(s))\,\ell(\rho_\nu(s)v)\,d\mu(s).$$
- `continuous_apply_averagedSection` proves continuity of $g\mapsto\ell(F(g))$ by applying
  `continuous_properKernelIntegral` to this formula, using `continuous_apply_inducingRep`
  for the scalar function of $s$.
