# Equisingular orbital integrals in stages: proof

`Langlands.Endoscopy.Weighted.Unramified.orbitalSlices` proves
[`OrbitalSlicesStatement`](OrbitalSlices.md) as the conjunction of
`twistedDiscriminant_prodCongr`, `LeviSlices.mem_generators` and
`LeviSlices.atClass_of_orbitData`. The statement page gives the
conventions and the source passages of Mœglin–Waldspurger, II.1.2 and
II.4.5; the proof below follows the Lean argument.

Write $G$ for `R.G`, $M$ for `D.M`, $\iota$ for `D.incl`,
$c_g(y)=g^{-1}yg$ for `R.space.conj g y`, $u$ for the indicator of
`R.coset`, $v(g)$ for `twistedWeight D.Φ D.a (D.height g)`, $f_g$ for
`D.test g` and $[f]$ for `O.test f`. For orbit measures `H`, $Z$ is
`H.Z`, and $\nu_{Z\backslash G}$, $\nu_{Z\backslash M}$ (`H.νM`) and
$\nu_{M\backslash G}$ (`D.ν`) are the quotient measures. For a coset $p$,
`p.out` is its chosen representative. $d(a)$ is `twistedDiscriminant F a`
and $D(a)=|d(a)|^{1/2}$ is `twistedDiscriminantFactor F a`, with the
residue-normalized absolute value $|\cdot|$.

## The relative discriminant

`twistedDiscriminant_prodCongr`: let $\det(1-b)\ne0$. Then $1-b$ is a unit
of the endomorphism ring by `LinearMap.isUnit_iff_isUnit_det`, so it is
injective. As linear maps on $L\times N$,
$1-(a\oplus b)=(1-a)\times(1-b)$, checked componentwise. Unfolding
$d$ to `detModuloKernel`, the block formula
`LeviDiscriminant.detModuloKernel_prodMap` for an injective second block gives
$$
 d(a\oplus b)=d(a)\det(1-b).
$$
`twistedDiscriminantFactor_prodCongr` applies multiplicativity of the
absolute value and `Real.sqrt_mul` to obtain
$D(a\oplus b)=D(a)\,|\det(1-b)|^{1/2}$ as complex numbers.

## Integration in stages at the chosen representatives

`integrable_integral_in_stages_out` concerns closed subgroups $Z\le H$ of
$G$ with compatible quotient measures, where the Haar measure on $Z$ is the
image of the one on $Z\cap H$ (`Z.subgroupOf H`). For
$\Phi$ strongly measurable and integrable on $Z\backslash G$, put
$$
 \Phi^\flat(p)=\int_{(Z\cap H)\backslash H}\Phi\bigl(q\cdot p_{\mathrm{out}}\bigr)\,dq
 \qquad(p\in H\backslash G),
$$
where $q\cdot g$ is `relativeLeftQuotientMap Z H g q`. The lemma shows that
$\Phi^\flat$ is integrable on $H\backslash G$ and that
$\int_{H\backslash G}\Phi^\flat=\int_{Z\backslash G}\Phi$.

The proof chooses a continuous normalizing function $\rho$ for $Z$
(`exists_continuous_isNormalizingFunction`) and forms the kernel
$\kappa$ = `quotientInStagesKernel hH ρ` from $H\backslash G$ to
$Z\backslash G$ of the module `Langlands.Analysis.Local.QuotientOrbitalInStages`.
By `IsCompatible.quotientInStagesKernel_comp` the composite
$\kappa\circ\nu_{H\backslash G}$ is $\nu_{Z\backslash G}$, and by
`IsCompatible.quotientInStagesKernel_mk` at $g=p_{\mathrm{out}}$ the measure
$\kappa(p)=\kappa(Hg)$ is the image of $\nu_{(Z\cap H)\backslash H}$ under
$q\mapsto q\cdot g$. Hence $\Phi^\flat(p)=\int\Phi\,d\kappa(p)$. Writing
$\nu_{Z\backslash G}$ as the composite of $\kappa$ with the constant kernel
at $\nu_{H\backslash G}$, Mathlib's `Integrable.integral_comp` gives the
integrability of $p\mapsto\int\Phi\,d\kappa(p)$ and `Kernel.integral_comp`
gives the iterated integral.

## The integrand on the fibers over the Levi quotient

- `LeviSlices.incl_symm_inv_smul`: for $h\in M$, the inverse of the
  corresponding Levi element acts on the class space so that
  $\iota\bigl(h^{-1}\cdot x\bigr)=c_h(\iota x)$; this is the field
  `conjugation` of `LeviSlices`.
- `LeviSlices.weight_mul_left`: $v(zg)=v(g)$ for $z\in Z$, from the field
  `invariant`, since $Z\le M$.
- `LeviSlices.twistedIntegrand_relativeLeftQuotientMap`: for
  $q\in(Z\cap M)\backslash M$ with representative $m$, the ambient
  integrand of the unit at $q\cdot g$ is
  $$
   u\bigl(c_{mg}(\iota x)\bigr)\,\omega(mg)\,v(mg)
   =\Bigl(f_g\bigl(m^{-1}\cdot x\bigr)\,\omega(m)\Bigr)\,\omega(g)v(g),
  $$
  that is, `D.leviOrbit H x (D.test g) q` times $\omega(g)v(g)$. It uses
  `relativeLeftQuotientMap_mk`, the field `unit` describing $f_g$,
  `incl_symm_inv_smul`, $c_{mg}=c_g\circ c_m$, multiplicativity of
  $\omega$, and $v(mg)=v(g)$ from `invariant`.
- `LeviSlices.integrand_out_eq`: if
  $\tau([f])=d\int_{Z\backslash M}$`leviOrbit`$(f)$ for every Levi test
  $f$, and $\varphi$ on $Z\backslash G$ satisfies the fiber formula of the
  previous item, then $I_\tau(g)$ = `D.integrand τ g` equals
  $d\int_{Z\backslash M}\varphi(q\cdot g)\,dq$, by pulling the constant
  $\omega(g)v(g)$ out of the integral.

## Orbital presentations give generators

`LeviSlices.mem_generators` (the second assertion). Unpack
`D.Orbital F Δ y τ`: a point $x$ over $y$, orbit measures with
$Z$ fixing $\iota x$ and $\omega|_Z=1$, linear automorphisms $a$ and $b$
with $\Delta(y)=\det(1-b)$, the Levi formula with constant $D(a)$, and the
strongly measurable integrable ambient integrand $\varphi$ with
$R.r(\tau)=D(a\oplus b)\int_{Z\backslash G}\varphi$.

- Support: by `OrbitalSpace.fiberSupport` with the finite set $\{y\}$
  (module `Langlands.Endoscopy.Weighted.OrbitalSupportProof`) it suffices
  that $\tau([f])=0$ whenever $f$ vanishes on the fiber over $y$. Each point
  $m^{-1}\cdot x$ lies over $y$ by the field `invariant` of the orbital
  space, so `leviOrbit` of such $f$ vanishes identically and the Levi
  formula gives $\tau([f])=0$.
- The discriminant: `twistedDiscriminantFactor_prodCongr` applies since
  $\det(1-b)=\Delta(y)\ne0$, and with the hypothesis on the ratio it reads
  $D(a\oplus b)=D(a)\cdot$`D.ratio y`.
- Integrability and the formula: `integrable_integral_in_stages_out` with
  $H=M$ and $\Phi=\varphi$ gives the integrability of
  $p\mapsto\int\varphi(q\cdot p_{\mathrm{out}})\,dq$ on $M\backslash G$ and
  its integral $\int_{Z\backslash G}\varphi$. By `integrand_out_eq` the
  function $p\mapsto I_\tau(p_{\mathrm{out}})$ is $D(a)$ times it, hence
  integrable, and
  $$
   R.r(\tau)=D(a)\,\mathrm{ratio}(y)\int_{Z\backslash G}\varphi
   =\mathrm{ratio}(y)\int_{M\backslash G}I_\tau(p_{\mathrm{out}})\,dp .
  $$
  The case $D(a)=0$ needs no separate treatment, since the identities are
  multiplied by $D(a)$, never divided by it.

## Proper incidence and local generation give the slice criterion

Two topological lemmas are used.

- `eventually_residueNormalizedAbsoluteValue_eq`: for $a\ne0$, $|z|=|a|$
  for $z$ near $a$. By continuity of the absolute value
  (`Plancherel.continuous_residueNormalizedAbsoluteValue`), $|z-a|<|a|$ near
  $a$, and the ultrametric inequality
  `residueNormalizedAbsoluteValue_add_le_max` applied to $z=(z-a)+a$ and
  $a=(a-z)+z$ gives both inequalities.
- `exists_isCompact_image_superset`: if $f:X\to W$ is an open surjection
  and $X$ is weakly locally compact, each compact $Q\subseteq W$ lies in
  $f(C)$ for a compact $C\subseteq X$. Each point of $Q$ has a preimage
  with a compact neighborhood whose image is a neighborhood; finitely many
  of these images cover $Q$.

`LeviSlices.atClass_of_orbitData` (the third assertion). From
`D.OrbitData F c` take the open neighborhood $U$ of $c$ over which the
projection from `D.incidence U` to $U$ is proper, and $\Delta$ continuous
at $c$ with $\Delta(c)\ne0$, together with the eventual ratio formula and
spanning by orbital distributions. Choose a compact neighborhood
$C\subseteq U$ of $c$ (`local_compact_nhds`). Its preimage in the incidence
is compact by properness, so its image $Q$ in $M\backslash G$ is compact,
and `exists_isCompact_image_superset` for the open quotient map
$G\to M\backslash G$ gives a compact $K\subseteq G$ with $Q\subseteq MK$.
For $y$ near $c$:

- If $x$ lies over $y\in C$ and $c_g(\iota x)$ is in the unit coset, then
  $(y,Mg)$ is in the incidence, so $Mg=Mk$ for some $k\in K$; with
  $m=kg^{-1}\in M$ one has $mg=k\in K$.
- The ratio at $y$ is $|\Delta(y)|^{1/2}$ and at $c$ is
  $|\Delta(c)|^{1/2}$; these agree since $|\Delta(y)|=|\Delta(c)|$ near $c$,
  by `eventually_residueNormalizedAbsoluteValue_eq` and continuity of
  $\Delta$ at $c$.
- The same equality of absolute values gives $\Delta(y)\ne0$, so every
  orbital distribution at $y$ is a generator by `mem_generators`, and the
  local dual at $y$, contained in the span of orbital distributions, is
  contained in the span of the generators.

This is `AtClass` at $c$ with the compact set $K$.
