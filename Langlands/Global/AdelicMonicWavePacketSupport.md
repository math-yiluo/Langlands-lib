# Wave-packet support from a monic central relation

Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426
(2023), 109107, journal pp. 31–32, uses central differential operators to
annihilate the wave-packet pairing by spectral polynomials in the proof of
Lemma 7.4. Dividing a compactly supported smooth test by a nonvanishing
annihilator gives the local vanishing used in Lemma 7.5. This module proves
that polynomial annihilation and division argument for a monic recurrence
with coefficients acting on a finite-dimensional test space.

## Statement

`MonicWavePacketSupportStatement` takes a real normed vector space `X` and a
finite-dimensional complex vector space `V` with its additive group and
module structures. It takes an affine multiplier `κ(x) = c + ell(x)`, where
`c` is complex and `ell` is a continuous real-linear map from `X` to `ℂ`
with `ell(d) ≠ 0` for some `d`. The space `B` of tests consists of complex
smooth compactly supported functions on all of `X`. The pairing is
represented by a complex-linear map `L : B →ₗ[ℂ] Module.Dual ℂ V` with
values in the algebraic dual.

For `r : ℕ`, let `D j` be a complex-linear endomorphism of `V` for each
`j : Fin r`, and let `M` multiply a test by `κ`. The hypothesis is

`L (M^r a) v + ∑ (j : Fin r), L (M^j a) (D j v) = 0`

for every test `a` and every `v : V`. The conclusion supplies a finite set
`S ⊆ ℂ` for which `κ ⁻¹' Sᶜ` is open and dense in `X` and `L a = 0` whenever
the topological support of `a` lies in `κ ⁻¹' Sᶜ`. The finite set consists of
scalar values of the multiplier. Their preimages can have positive dimension
in `X`. The statement uses linearity of the pairing and imposes no continuity
condition on `L`.

## Proof

`monicWavePacketSupport` first identifies powers of multiplication by `κ`
with multiplication by the pointwise powers of `κ`. The algebraic helper
uses the finite-dimensional space `W = Fin (r + 1) → Module.Dual ℂ V`.
Send a test `a` to the vector `J a` with coordinate `i` equal to `L (M^i a)`.
The endomorphism `C` of `W` shifts the first `r` coordinates forward
and sends the last coordinate to the negative sum of the forward
coordinates acted on by the dual maps of `D j`. The recurrence at `M a`
gives `C (J a) = J (M a)` at the last coordinate. At the other coordinates
this is the power law for `M`. The construction also handles `r = 0` using
the empty sum.

Cayley–Hamilton gives a monic characteristic polynomial `p` for `C`.
`Langlands.LinearAlgebra.aeval_intertwines` transfers its action through
`J`. Evaluating coordinate zero gives `L (p(M) a) = 0`. Take `S` to be
the roots of `p`. The composite `p ∘ κ` is smooth, so its nonvanishing
set is open. Through each `x`, the line `t ↦ x + t • d` takes distinct
values under `κ`. Only finitely many points of that line map into `S`,
so `x` belongs to the closure of the nonvanishing set.

For a test `a` supported in this open set, divide pointwise by `p ∘ κ`.
The quotient is smooth near the support because the denominator is
nonzero there. Away from the topological support it is locally zero.
Its support is contained in the compact support of `a`. Polynomial
evaluation of `M` is multiplication by `p ∘ κ`, so applying `p(M)` to
the quotient gives `a` and the annihilation identity gives `L a = 0`.
