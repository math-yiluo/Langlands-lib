# Units of Weil frames of regular complex period modules

Let `A` be a complex abelian scheme with a rational action `i` of a finite
`ℚ`-algebra `D` whose rational periods are free of rank one over `D`, so that
a rational regular frame `f` (a `D`-linear isomorphism from `D` to the
rational periods `ℚ ⊗ H₁(A, ℤ)`) exists.

- `adelicRegularPeriodFrame f` extends `f` to the finite adeles and composes it
  with the finite-adelic period comparison of `ComplexAdelicWeil`, giving a
  finite-adelic Tate frame `f_{𝔸_f}` of `A`.
- `periodFrameUnit f η` is the unit `w` of the ambient algebra `𝔸_f ⊗ D`
  comparing an actual adelic Tate frame `η` with that frame:
  `periodFrameUnit_spec` states `η(x) = f_{𝔸_f}(x · w)` for every `x`. No
  further condition is imposed on `w`, and `w` depends on the choice of `f`
  (see `ComplexRegularFrameChange`).
- `normalizedRegularForm_baseChange`: the normalized regular form of a complex
  Riemann form `Ω` is `N(x, y) = −E(f x, f y)`, the negative of the rational
  Riemann form `E` of `Ω` transported to `D` along `f`. The lemma states this
  formula after extension of scalars to any commutative `ℚ`-algebra `R`.
- `periodFrameUnit_normalizedForm`: let `λ` be a polarization and assume the
  finite Weil–Riemann formula for `λ` and `Ω` (hypothesis `hB`): for every
  `n > 0` and lattice vectors `x, y`, the finite Weil value of `λ` at level `n`
  is `ζ_n^{Ω(x, y)}`, where `ζ_n` is the root of unity fixed by the sign
  `ε = ±1`. If `η` is Weil-compatible for a rational form `ψ` on `D`, which
  means that it carries the Weil pairing of `λ` to a unit multiple of `ψ`,
  then there is `c ∈ 𝔸_f^×` with `N(x w, y w) = c · ψ(x, y)` for the extended
  normalized form `N` and the frame unit `w`.
- `periodFrameUnit_form` is the special case in which `N` is the twist of `ψ`
  by a unit `s` of `D`, `N(x, y) = ψ(x s, y)`. Its conclusion reads
  `ψ(x w s, y w) = c · ψ(x, y)`.

The frame unit is an ambient unit and in general not an element of the
similitude group `G(𝔸_f)` of the reference form. If `ψ` is nondegenerate
and `ψ(x b, y) = ψ(x, y σ(b))` for an involution `σ` of `D`, the conclusion
of `periodFrameUnit_form` amounts to `w s σ(w) = c`, while a similitude `g`
satisfies `g σ(g) = c`. For example,
on `M₂(ℚ(i))` with the adjoint involution of `diag(1, −1)`, the units
`a = diag(2, 1)`, `s = a σ(a)` and `w = a⁻¹` satisfy `w s σ(w) = 1`, but
`w σ(w) = diag(1/4, 1)` is not scalar. A group coordinate exists only after an
identification of forms. Transport the period to a chosen form of its class
and compare the transported frame unit `w` with a reference frame `w₀` of
that form. The comparison `w₀ w⁻¹` is a similitude
(`AlgebraInvolution.RegularFormFrame.toSimilitude`), and this is the finite
coordinate used by `HarrisRegularPeriod.periodLevelEquiv`. R. E. Kottwitz,
*Points on Some Shimura Varieties Over Finite Fields*, J. AMS 5 (1992), §8,
pp. 399–400, proceeds in the same way: once an isomorphism between the
skew-Hermitian module of the point and the reference module is chosen, the
level structure becomes an element of `G(𝔸_f)` modulo the level.
