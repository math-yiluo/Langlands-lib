# Units of the coset-kernel Hecke algebra

The module `Langlands.Representation.Hecke.CosetKernelUnits` (namespace
`Langlands.Hecke.CosetKernel`) adds closure and invertibility facts to the coset-kernel
formalism of `Langlands.Representation.Hecke.CosetKernel`. The setting is the same: a group
`G`, a subgroup `J`, a commutative ring `k` and a representation `ρ` of `J` on a `k`-module
`W`. The kernels are maps `G → End_k(W)`. Coset convolution `conv J` and the unit kernel
`unit ρ` are those of `CosetKernel`. They agree with Bushnell–Kutzko (1993), §4.1, printed
p. 143, in the setting of that section: `k = ℂ`, `G` a locally profinite unimodular group,
`J` a compact open subgroup (the `K` of §4.1) normalized to have Haar measure one, and `ρ` a
continuous (equivalently, smooth) representation of `J` on a finite-dimensional complex
vector space `W`. There `conv J` and `unit ρ` are the convolution and the unit of the algebra
of `End_ℂ(W)`-valued functions denoted `H(G, ρ̌)`, where `ρ̌` is the contragredient of `ρ`.

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), `bushnell-kutzko-1993-admissible-dual-gln` (SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`; PDF page = printed page
+ 12): §4.1, printed pp. 143–144, including the proof of (4.1.1). The results below are
elementary algebra in this formalism. The source does not state them separately; it uses the
same arguments in the proofs of (5.6.8) and (5.6.10), printed pp. 190–191.

## Closure

- `IsHeckeKernel.add`, `IsHeckeKernel.smul`: the Hecke kernels form a `k`-submodule; sums and
  scalar multiples of kernels with `IsHeckeKernel ρ` again satisfy it.
- `isCosetFinite_add`, `isCosetFinite_smul`: the same for `IsCosetFinite J`.

## Invertible kernels

- `IsConvUnit J ρ f` (definition) says that there is a kernel `p` with `IsHeckeKernel ρ p`
  and `IsCosetFinite J p` such that `conv J f p = unit ρ` and `conv J p f = unit ρ`. This is
  the conclusion of the Library statement `PositiveDepthTypeHeckeInvertibilityStatement` for
  `f = cosetKernel ρ x Θ`.
- `isConvUnit_unit`: `unit ρ` is invertible.
- `IsConvUnit.conv`: if `f` and `g` are coset-finite Hecke kernels and both are invertible, then
  `conv J f g` is invertible, with inverse `conv J q p` for inverses `p` of `f` and `q` of `g`.
- `IsConvUnit.smul`: if `f` is coset-finite and invertible and `c ∈ kˣ`, then `c • f` is
  invertible, with inverse `c⁻¹ • p`.
- `isConvUnit_of_quadratic`: if `f` is a coset-finite Hecke kernel with
  `conv J f f = a • unit ρ + b • f`, where `a ∈ kˣ` and `b ∈ k`, then `f` is invertible, with
  inverse `a⁻¹ • (f − b • unit ρ)`. In BK93 the standard generators `[sᵢ]` of the affine
  Hecke algebra `H(m, z)` satisfy `([sᵢ] + 1)([sᵢ] − z) = 0` by (5.4.6)(ii), printed p. 179.
  Main Theorem (5.6.6), printed p. 190, uses `H(e, q_E^f)`, that is `z = q_E^f`. So, for
  `1 ≤ i ≤ e − 1`, the normalized generator images `X = Ψ[sᵢ]` in `H(G, λ)`, supported on
  `J sᵢ J`, satisfy `(X − q_E^f 𝟙)(X + 𝟙) = 0` (printed p. 191). Here `𝟙` is the unit element
  of §4.1, and `X * X = q_E^f 𝟙 + (q_E^f − 1) X`. A nonzero scalar multiple `cX` satisfies
  `(cX) * (cX) = c² q_E^f 𝟙 + c (q_E^f − 1) (cX)`. This is again a relation of the above
  shape with unit constant coefficient `a = c² q_E^f`, but its coefficients depend on `c`.
  The anti-isomorphism `H(G, λ) → H(G, λ̌)` of printed p. 143 preserves the unit and squares,
  so it carries such relations to the algebra of kernels used here.

## Kernels supported on one double coset

- `IsHeckeKernel.isIntertwinerAt`: for a Hecke kernel `f` and `g ∈ G`, the value `f(g)`
  satisfies `IsIntertwinerAt ρ g⁻¹ (f g)`. That is, `f(g) ∘ ρ(g⁻¹ h g) = ρ(h) ∘ f(g)` whenever
  `h ∈ J` and `g⁻¹ h g ∈ J`.
- `eq_cosetKernel`: a Hecke kernel `f` that vanishes off `J x⁻¹ J` equals
  `cosetKernel ρ x (f x⁻¹)`. This is the converse half of the correspondence in the proof of
  BK93 (4.1.1) between functions supported on one double coset and intertwining operators.
- `cosetKernel_smul`: `cosetKernel ρ x (c • T) = c • cosetKernel ρ x T`.
