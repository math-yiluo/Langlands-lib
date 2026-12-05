# Regular periods of Weil-framed complex polarized actions

This module constructs the regular period attached to a polarized complex
action with a Weil-compatible Tate frame. Apart from `ofFrameEquation`, the
declarations fix a polarization `λ`, a rational regular frame `f` and a
complex Riemann form `Ω` on the period lattice, linked to `λ` by the finite
Weil–Riemann formula `hB`: for every `n > 0` and lattice vectors `x, y`, the
finite Weil value of `λ` at level `n` is `ζ_n^{Ω(x, y)}` for the root of unity
`ζ_n` fixed by a sign `ε = ±1` (as in `ComplexRegularWeilFrames`). The
normalized period form is that of `Ω` and `f`. Weil compatibility of a Tate
frame refers to the Weil pairing of `λ` and the Harris trace form `ψ`.

- `ofFrameEquation` builds a `HarrisRegularPeriod` from a symmetric rational
  unit `s` with complex-action data for its twist and a finite-adelic unit `g`
  with `g · s · σ(g) = c` for a finite-adelic unit `c`: the real factorization
  of `s` comes from the real Hodge comparison (`HarrisRealHodgeComparisonStatement`,
  taken as a hypothesis), and `s = c · g⁻¹ · σ(g⁻¹)` gives the finite factor.
  `ofFrameEquation_unit`, `ofFrameEquation_hodge_hom` and `ofFrameEquation_frame`
  compute its components.
- `normalizedRegularForm_respectsInvolution`: under `hB`, if the Tate module
  admits a frame Weil-compatible for `λ` and `ψ`, the normalized period form
  of `Ω` has as left adjoint the positive involution of the auxiliary
  skew-twisted algebra `D.harrisHodgePELAlgebra C` (the involution for which
  `ψ(b x, y) = ψ(x, b* y)`, `harrisHodgePELForm_left`), not the original
  Harris involution, which is the right adjoint of `ψ`
  (`harrisHodgePEL_rightAdjoint`).
- `periodFrameUnit_frameEquation`: under `hB`, if the normalized period form
  is the twist of `ψ` by `s`, the frame unit `g` of every Weil-compatible
  frame satisfies the frame equation `g · s · σ(g) = c` of the twisted form
  for some `c ∈ 𝔸_f^×`. This is not the similitude equation `g · σ(g) = c`:
  `g` is a unit of `𝔸_f ⊗ A`, and a similitude coordinate arises only after
  transport to a chosen form (`HarrisRegularPeriodQuotient`).
- `weilFramePeriod` takes `HarrisRealHodgeComparisonStatement`, the link
  `hB`, a supplied symmetric twist unit `s` with
  `normalizedRegularForm Ω = twist of ψ by s`, a Hodge structure
  `H : HarrisRegularHodge D C s` for that twist, and a Weil-compatible frame
  `η`. It verifies the local form conditions (the real factor from the real
  Hodge comparison, the finite factor from the frame equation above) and
  returns the regular period `HarrisRegularPeriod.ofFrameEquation` with
  form `s`, Hodge structure `H` and frame the frame unit of `η`. Its
  signature relates `H` to nothing else: the Hodge structure is whatever was
  supplied.
- `exists_weilFramePeriod`: under `HarrisRealHodgeComparisonStatement`,
  `hB`, and the hypothesis that the characteristic polynomials of the
  rational action on the Lie algebra are the complex conjugates of the
  Kottwitz polynomials, every Weil-compatible frame gives a regular period
  whose twist unit is that of the normalized period form of `Ω`, whose Hodge
  homomorphism is the conjugated period complex structure
  (`conjugateHom (realRegularPeriodHom f)`), and whose frame is the frame unit
  of the Weil frame. The recovery of the conjugated complex structure is
  this theorem's content; it chooses `s` and `H` by
  `exists_harrisRegularHodgeOfComplexPeriods` and applies `weilFramePeriod`.

The construction follows the description of complex points of PEL Shimura
varieties in R. E. Kottwitz, *Points on Some Shimura Varieties Over Finite
Fields*, J. AMS 5 (1992), §8, pp. 398–400, with the Hodge structure taken from
the Lie algebra and the conjugated complex structure because of the
normalization of the reflex embedding.
