# Weil frames and Weil adjoints from complex period data

Given a complex abelian scheme with a rational action of `D` and a rational
regular frame `f`, this module builds finite-adelic Tate frames from units of
the ambient algebra `𝔸_f ⊗ D`. These frames are used to prove surjectivity of
the period description of complex points.

- `regularMulRightOperator w` is right multiplication by a unit `w` of
  `R ⊗ D`, as an automorphism of `R ⊗ D` that is linear for the left action.
- `unitAdelicFrame f w` is the finite-adelic frame `x ↦ f_{𝔸_f}(x · w)` of `f`
  precomposed with right multiplication by `w`. Its frame unit is `w`
  (`periodFrameUnit_unitAdelicFrame`).
- `unitWeilFrame` assumes the finite Weil–Riemann formula for a polarization
  `λ` and a complex Riemann form `Ω` (hypothesis `hB`): for every `n > 0` and
  lattice vectors `x, y`, the finite Weil value of `λ` at level `n` is
  `ζ_n^{Ω(x, y)}`, where `ζ_n` is the root of unity fixed by the sign
  `ε = ±1`. Let `w` be a unit of `𝔸_f ⊗ D` and `c ∈ 𝔸_f^×` with
  `N(x w, y w) = c · ψ(x, y)` for the extended normalized period form `N` and
  the extended rational form `ψ`. Then `unitAdelicFrame f w` is an actual
  Weil-compatible Tate frame for `ψ`. Its Weil multiplier is `−c` because `N`
  is the negative of the transported Riemann form.
- `rationalWeilAdjoint_of_riemannForm`: under the same Weil–Riemann formula,
  endomorphisms adjoint for the rational Riemann form of `Ω` are adjoint for
  the rational Weil pairing pulled back along `λ`.

The input of `unitWeilFrame` is an ambient unit satisfying the form
comparison. A unit of the similitude group `G(𝔸_f)` does not satisfy this
comparison in general. A group element determines such a unit only after a
reference frame `w₀` of the same form has been chosen. The frame with
similitude coordinate `g` is `g⁻¹ w₀`
(`AlgebraInvolution.RegularFormFrame.ofSimilitude`). Compare R. E. Kottwitz,
*Points on Some Shimura Varieties Over Finite Fields*, J. AMS 5 (1992), §8,
pp. 399–400. There a level structure is identified with an element of
`G(𝔸_f)` modulo the level, after an isomorphism with the reference
skew-Hermitian module has been chosen.
