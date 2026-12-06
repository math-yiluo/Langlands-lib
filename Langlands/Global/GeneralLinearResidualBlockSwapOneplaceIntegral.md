# The finite-place integral of the ordinary block-swap section fiber

Throughout, `F` is a number field whose additive adele quotient is compact
(`[CompactSpace (AdeleQuotient F)]`, an instance assumed by every theorem below
that involves a section), `T` and `T'` are cuspidal realizations of ranks `r + 1`
and `t + 1`, `φ` is a function on `GL_{r+t+2}` of the adeles, and `v` is a finite
place. `localBlockSwapMeasure r t v` is the additive Haar measure on the
`(t + 1) × (r + 1)` matrices over the completion at `v` that gives the integral
matrices mass one.

## Section hypotheses

`IsSection T T' φ` says that `φ` is a smooth, right `K`-finite section of the
representation induced from the upper parabolic with blocks of sizes `r + 1` and
`t + 1`: it is left invariant under the unipotent radical, and for every `k` in
the standard maximal compact subgroup its normalized Levi slice
`m ↦ δ_P(m)^(-1/2) φ(m k)` is a finite linear combination of products
`x(m₁) y(m₂)` of a cusp form `x` of `T` and a cusp form `y` of
`dualRealization T'`, a realization of the contragredient of `T'`. Thus the
inducing representation is the tensor product of `T` with the contragredient of
`T'`, not with `T'` itself.

`IsSphericalSectionOutside T T' S φ` says that `φ` is right invariant under
`GL_{r+t+2}(𝒪_w)`, embedded at `w`, for every finite place `w ∉ S`
(`IsSphericalOutside`), and that each normalized Levi slice above is a finite
linear combination of such products in which `x` and `y` are themselves fixed by
the integral subgroups at every finite place outside `S`.

## Definition

`blockSwapSectionFiberIntegral v φ s g Z` is the integral, against
`localBlockSwapMeasure r t v`, of the local fiber
`X ↦ blockSwapTwistedKernel φ s g (localMatrix v X + Z)`: the ordinary twisted
kernel at the adelic matrix `Z` with its `v`-component translated by the local
matrix `X`.

## Continuity

- `continuous_blockSwapTwistedKernel`: for a section `φ` (`IsSection T T' φ`),
  the kernel `blockSwapTwistedKernel φ s g` is continuous on the adelic
  matrices. It is the twisted section composed with the continuous map
  `Y ↦ w · u(Y) · g` into the adelic group.
- `continuous_blockSwapSectionFiber`: the local fiber at `Z` is continuous,
  since the inclusion of a local matrix into the adelic matrices is continuous.
- `continuous_blockSwapSphericalKernel`: for spherical parameters `d` attached
  to presentations `D` of `T` and `D'` of `T'` at a place outside both
  exceptional sets, the Borel kernel `d.kernel s` is continuous, because it is
  constant on each coset of the open subgroup of integral matrices.

## The integral at an integral base point

`blockSwapSectionFiberIntegral_eq_mul` assumes:

- `IsSection T T' φ` and `IsSphericalSectionOutside T T' S φ` (both conditions
  of the previous section), with `v ∉ S`;
- spectral presentations `D` of `T` and `D'` of `T'` with `v` outside both
  exceptional sets, spherical parameters `d : BlockSwapSphericalParameters D D' v`
  for them at `v`, and a presentation `Dd` of `dualRealization T'`, the second
  inducing block, with `v` outside its exceptional set;
- an adelic matrix `Z` whose `v`-component has integral entries, and a point
  `g` whose `v`-component lies in the integral subgroup of `GL_{r+t+2}` at `v`;
- integrability of the ordinary local fiber at `Z` and of `d.kernel s`, both
  against `localBlockSwapMeasure r t v`.

It concludes

`blockSwapSectionFiberIntegral v φ s g Z = (∫ X, d.kernel s X) * blockSwapTwistedKernel φ s g Z`.

The proof averages both integrands over the compact Levi.
`integral_localBlockSwapCompactAverage` shows that this average preserves the
integral of a continuous integrable function. `localBlockSwapCompactAverage_fiber_eq`
identifies the averaged ordinary fiber pointwise with the averaged Borel kernel
multiplied by `blockSwapTwistedKernel φ s g Z`, and the constant factor leaves
the integral.

## The Euler-factor quotient

`exists_blockSwapSectionFiberIntegral_eq_eulerFactor` assumes a finite set `S`
of finite places containing the exceptional sets of spectral presentations `D` of
`T`, `D'` of `T'` and `Dd` of `dualRealization T'`, together with
`IsSection T T' φ` and `IsSphericalSectionOutside T T' S φ`. Here `D'` presents
the representation whose contragredient is the second inducing block, and `Dd`
presents that inducing block itself. It gives one real `σ` such that, for every
`s` with
`σ < Re s`, every finite place `w ∉ S`, every `Z` integral at `w` and every `g`
integral at `w`, if the ordinary local fiber at `Z` is integrable then

`blockSwapSectionFiberIntegral w φ s g Z = (L_w(s) / L_w(s + 1)) * blockSwapTwistedKernel φ s g Z`,

where `L_w(s) = partialEulerFactor D D' hD hD' w s` is the unramified pair
Euler factor `1 / ∏_{i,j} (1 - a_i b_j q_w^{-s})` built from the Satake spectra
`a`, `b` presented by `D` and `D'` at `w`. The quotient is the scalar for the
additive Haar measure of volume one on the integral matrices. The parameter `s`
is the difference `λ₁ - λ₂` of the inducing exponents: the twist
`blockSwapTwistedKernel` multiplies `φ` by `H^s`, where `H^s` is
`|det m₁|^{s(t+1)/(r+t+2)} |det m₂|^{-s(r+1)/(r+t+2)}` on the Levi. The abscissa `σ` and the value of
the spherical integral come from `exists_localBlockSwapSphericalFactors`, which
also gives integrability of `d.kernel s`; the parameters `d` exist at every
`w ∉ S` by `BlockSwapSphericalParameters.nonempty`.

Integrability of the ordinary fiber is a hypothesis here, not a conclusion.

## Source

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
§I.1, pp. 606–607, normalize the local intertwining operators: with the local
field carrying the self-dual Haar measure for a fixed additive character `ψ`, the
two-block operator for inducing data `π₁|det|^{λ₁} ⊗ π₂|det|^{λ₂}` is divided by
`L(λ₁ - λ₂, π₁ × π₂^∨) / (L(1 + λ₁ - λ₂, π₁ × π₂^∨) ε(λ₁ - λ₂, π₁ × π₂^∨, ψ))`,
where `π₂^∨` is the contragredient of `π₂`.
§II.3, p. 647, uses that the normalized operators preserve the spherical vector
at almost all places. Here `π₁ = T` and `π₂ = dualRealization T'`, so
`π₂^∨` has the Satake spectra of `T'`; this is why the Euler factor is formed from
the spectra presented by `D` and `D'`, with `s = λ₁ - λ₂`. The theorem above
computes the unnormalized local integral of a section at one place, with the
volume-one measure. It specializes only the L-factor quotient: the epsilon factor
and any additive-character normalization of the measure are not part of the Lean
statement.
