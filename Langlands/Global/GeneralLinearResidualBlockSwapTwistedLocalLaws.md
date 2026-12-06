# Local integral laws of the ordinary block-swap section kernel

Throughout, `F` is a number field whose additive adele quotient is compact
(`[CompactSpace (AdeleQuotient F)]`), `T` and `T'` are cuspidal realizations of
ranks `r + 1` and `t + 1`, and `φ` is a function on `GL_{r+t+2}` of the adeles.
`localBlockSwapMeasure r t v` is the additive Haar measure on the
`(t + 1) × (r + 1)` matrices over the completion at a finite place `v` that gives
the integral matrices mass one, and `blockSwapLocalFiber v f Z X` is
`f (localMatrix v X + Z)`, the function `f` of adelic matrices with the
`v`-component of `Z` translated by the local matrix `X`.

## Definition

`HasBlockSwapLocalLaw v f L Z` is the proposition that the local fiber
`X ↦ blockSwapLocalFiber v f Z X`

- is integrable for `localBlockSwapMeasure r t v`;
- satisfies `blockSwapLocalFiber v f Z (X + Y) = blockSwapLocalFiber v f Z X`
  for every local matrix `X` and every local matrix `Y` with integral entries;
- has integral `∫ X, blockSwapLocalFiber v f Z X = L * f Z`.

These are exactly the three conditions on a base point `Z` that
`setIntegral_integralOutside_cons_eq_mul_of_fiberIntegral` requires almost
everywhere, and that
`intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul_of_fiberIntegrals`
requires at every place outside `S` with `L` the local Euler-factor quotient.

## The local laws of the twisted section kernel

`exists_ae_blockSwapTwistedKernel_localLaws` assumes:

- a finite set `S` of finite places containing the exceptional sets of spectral
  presentations `D` of `T`, `D'` of `T'` and `Dd` of `dualRealization T'`;
- `IsSection T T' φ`: `φ` is a smooth, right `K`-finite section of the
  representation induced from the upper parabolic with blocks of sizes `r + 1`
  and `t + 1`, whose normalized Levi slices `m ↦ δ_P(m)^(-1/2) φ(m k)` are finite
  linear combinations of products of a cusp form of `T` and a cusp form of
  `dualRealization T'`, a realization of the contragredient of `T'`;
- `IsSphericalSectionOutside T T' S φ`: `φ` is right invariant under
  `GL_{r+t+2}(𝒪_w)` for every finite place `w ∉ S`, and its normalized Levi
  slices are finite linear combinations of such products of cusp forms fixed by
  the integral subgroups at every finite place outside `S`.

It gives one real `σ` with the following property. Let `s` be a complex number
with `σ < Re s`, and let `g` be an adelic point of `GL_{r+t+2}` whose component
at every finite place `w ∉ S` lies in `GL_{r+t+2}(𝒪_w)`. Let `haar` be a
left-invariant measure on the adelic `(t + 1) × (r + 1)` matrices for which the
kernel `blockSwapTwistedKernel φ s g` is integrable. Then for every finite set
`A` of finite places and every finite place `w ∉ S` with `w ∉ A`, almost every
`Z` in `integralOutside F r t A` (for `haar`) satisfies

`HasBlockSwapLocalLaw w (blockSwapTwistedKernel φ s g) (L_w(s) / L_w(s + 1)) Z`,

where `L_w(s) = partialEulerFactor D D' hD hD' w s` is the unramified pair Euler
factor built from the Satake spectra presented by `D` and `D'` at `w`. The set
`A` need not contain `S`.

## Proof

A point `Z` of `integralOutside F r t A` has integral `w`-component because
`w ∉ A` (`measurableSet_integralOutside` makes this an almost-everywhere
statement for the restricted measure). At such `Z`:

- invariance under integral translations is
  `blockSwapLocalFiber_twistedKernel_add_integral`, from the right invariance
  part of `IsSphericalSectionOutside` and the integrality of `g` at `w`;
- the fiber is continuous (`continuous_blockSwapSectionFiber`), hence almost
  everywhere strongly measurable.

`ae_integrable_blockSwapLocalFiber` then turns the integrability of the kernel
for `haar` into integrability of almost every fiber. Finally
`exists_blockSwapSectionFiberIntegral_eq_eulerFactor`, applied with the same `σ`
for every `s`, `w`, `Z` and `g`, identifies the integral of an integrable fiber at
an integral base point with `L_w(s) / L_w(s + 1)` times the kernel at `Z`.

## The global integral

`exists_integral_blockSwapTwistedKernel_eq_partialBlockSwapScalar_mul` has the
same hypotheses on `S`, `D`, `D'`, `Dd` and `φ`. It gives one real `σ` such that
for every `s` with `σ < Re s`, every `g` integral at every finite place outside
`S` as above, and every left-invariant measure `haar` on the adelic
`(t + 1) × (r + 1)` matrices for which `blockSwapTwistedKernel φ s g` is
integrable,

`∫ Y, blockSwapTwistedKernel φ s g Y = partialBlockSwapScalar D D' hD hD' s * ∫ Y in integralOutside F r t S, blockSwapTwistedKernel φ s g Y`,

both integrals for `haar`. Here `partialBlockSwapScalar D D' hD hD' s` is the
quotient `L^S(s) / L^S(s + 1)` of the partial pair Euler products over the finite
places outside `S`.

The real `σ` is the larger of the abscissa of `hasProd_partialBlockSwapScalar`,
which gives the convergence of the product of the local quotients
`L_w(s) / L_w(s + 1)` over `w ∉ S` to `partialBlockSwapScalar D D' hD hD' s`, and
the abscissa of `exists_ae_blockSwapTwistedKernel_localLaws`. For a finite set
`A ⊇ S` and a place `w ∉ A`, the local laws turn the integral over
`integralOutside F r t (cons w A)` into `L_w(s) / L_w(s + 1)` times the integral
over `integralOutside F r t A`
(`setIntegral_integralOutside_cons_eq_mul_of_fiberIntegral`), and the exhaustion
theorem `integral_eq_hasProd_mul_setIntegral` assembles these steps.

## Source

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
§I.1, pp. 606–607, divide the local two-block intertwining operators by the
quotient `L(λ₁ - λ₂, π₁ × π₂^∨) / (L(1 + λ₁ - λ₂, π₁ × π₂^∨) ε(λ₁ - λ₂, π₁ × π₂^∨, ψ))`,
and §II.3, p. 647, uses that the normalized operators preserve the spherical
vector at almost all places. With `π₁ = T`, `π₂ = dualRealization T'` and
`s = λ₁ - λ₂`, the first theorem gives the unnormalized local integral at every
place outside `S` simultaneously for almost every base point, with the
volume-one measure on the integral matrices, and the second assembles these
into the partial L-function quotient that MW factor out of the global operator. Only the L-factor quotient appears;
the epsilon factor and the additive-character normalization of the measure are
not part of the Lean statement.
