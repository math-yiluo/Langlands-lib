# Appell–Humbert data of line bundles on complex abelian schemes

This module states the Appell–Humbert description of a line bundle on a complex
abelian scheme in a form that refers only to algebraic sections and to the actual
exponential. It also states two consequences: the formula for the finite Weil
values of an ample line bundle, and the positivity of the Hermitian form of an
ample line bundle. The module defines these propositions and does not prove them.
`ComplexAmpleWeilFormReduction` derives `ComplexAmpleWeilFormStatement` from the
three of them.

Throughout, `A` is an abelian scheme over `Spec ℂ`, `u : ComplexExponential A` is
an exponential `exp : ℂ^d → A(ℂ)` with `d = u.dimension`, and
`Λ = u.periodLattice` is its kernel.

## Definitions

- `ComplexIntegralAlternatingForm Λ` packages a real bilinear form `E` on `ℂ^d`
  (`realForm`) with an integral bilinear form on `Λ` (`integralForm`) such that
  `E` restricted to `Λ × Λ` is the integral form, `E` is alternating, and
  `E(i x, i y) = E(x, y)`. These are the fields of `ComplexRiemannForm` without
  the positivity condition. By Mumford's lemma on printed p. 19, such `E` are
  exactly the imaginary parts of the Hermitian forms `H` whose imaginary part is
  integral on `Λ`.
- `appellHumbertHermitian E x y = E(i x, y) + i E(x, y)`. It is defined for any
  real bilinear form `E`. When `E` is alternating and `i`-invariant, as for
  `E = F.realForm` with `F : ComplexIntegralAlternatingForm Λ`, it is Mumford's
  Hermitian form `H` with `Im H = E` (printed p. 19). It is then complex linear
  in `x` and conjugate linear in `y`.
- `appellHumbertFactor E α l z = α(l) · exp(π H(z, l) + (π / 2) H(l, l))`, with
  `H = appellHumbertHermitian E`, is the canonical-factor expression of the lemma
  on printed p. 20. It is defined for any `E` and any `α : Λ → ℂ`. It is
  Mumford's factor of automorphy `e_l(z)` of `L(H, α)` when `E` is alternating,
  `i`-invariant and integral on `Λ`, as for `E = F.realForm`, and `α` is a
  unitary semicharacter for `E`: `|α(l)| = 1` and
  `α(l₁ + l₂) = exp(π i E(l₁, l₂)) α(l₁) α(l₂)`. Without the semicharacter law
  the expression need not be a factor of automorphy. For instance `E = 0` and
  `α ≡ −1` give `e_0(z) = −1`, while a factor of automorphy has `e_0 = 1`.
  Under `IsAppellHumbert` the semicharacter law holds, as shown below.
- `ComplexExponential.expPoint u z` is the scheme point of `A` underlying the
  complex point `exp z`.
- `ExponentialCoordinate u L` records a holomorphic trivialization of the
  pullback of the analytic line bundle of `L` along `exp`. It assigns to each
  algebraic section `e` of `L` over a Zariski open `U` a function
  `coord U e : ℂ^d → ℂ`. Its values are only meaningful at `z` with
  `exp z ∈ U`, and there the following hold. The coordinate is additive in
  `e`. It multiplies by the value at `exp z` of a regular function on `U`
  (`complexLocalValue`). It agrees with the coordinate of the restriction of
  `e` to a smaller open set containing `exp z`. It is complex analytic at `z`.
  Finally, at every `z` some local section has a nonzero coordinate.

  Such a structure is the same as a nowhere-vanishing holomorphic section `s` of
  `exp^*(L^an)`, with `coord U e z` the ratio of `e(exp z)` to `s(z)`. Given the
  coordinates, take a local generator `f` of `L` near `exp z`. The smul and
  restriction conditions show that `f(exp z) / coord(f)(z)` does not depend on
  the choice of `f`, and the nondegeneracy condition makes it nonzero. Every
  holomorphic line bundle on `ℂ^d` is trivial, so such coordinates exist for
  every `L`.
- `ExponentialCoordinate.IsAppellHumbert c F α`, for
  `F : ComplexIntegralAlternatingForm Λ` with `E = F.realForm` and
  `H = appellHumbertHermitian E`, says that `α` takes values of absolute value
  `1` and that every coordinate function transforms by the canonical factor
  `e_l(z) = appellHumbertFactor E α l z`:
  `coord U e (z + l) = e_l(z) · coord U e z` for every period `l` and every `z`
  with `exp z ∈ U`. Because `F` is integral, alternating and `i`-invariant,
  `H` is Hermitian with `Im H = E` integral on `Λ`. The condition also implies
  that `α` is a semicharacter for `E` (derived in the next paragraph), so
  `(H, α)` are data as in Mumford's lemma on printed p. 20 and `e_l(z)` is
  their factor of automorphy. Since `exp (z + l) = exp z`, the condition then
  says that the analytic line bundle of `L` is Mumford's `L(H, α)`, the
  quotient of `ℂ × ℂ^d` by `(λ, z) ↦ (e_l(z) λ, z + l)` (printed p. 20). Its
  sections are the theta functions, with `θ(z + l) = e_l(z) θ(z)` (printed
  p. 30).

  The semicharacter law `α(l₁ + l₂) = exp(π i E(l₁, l₂)) α(l₁) α(l₂)` of that
  lemma is not part of the condition, because it follows from it. Given
  `z`, nondegeneracy gives a section `e` over some `U ∋ exp z` with
  `coord U e z ≠ 0`. All points `z + l` lie over `exp z ∈ U`. Applying the
  transformation law at `z` for `l₁`, and then at `z + l₁` for `l₂`, gives
  `coord U e (z + l₁ + l₂) = e_{l₂}(z + l₁) e_{l₁}(z) coord U e z`. Applying it
  at `z` for `l₁ + l₂` gives `e_{l₁ + l₂}(z) coord U e z`. Cancelling the
  nonzero coordinate yields the cocycle law
  `e_{l₁ + l₂}(z) = e_{l₂}(z + l₁) e_{l₁}(z)`. Expanding the exponents with the
  sesquilinearity of `H`, the cocycle law reads
  `α(l₁ + l₂) = exp((π / 2)(H(l₁, l₂) − H(l₂, l₁))) α(l₁) α(l₂)`. Since `H` is
  Hermitian with `Im H = E`, `H(l₁, l₂) − H(l₂, l₁) = 2i E(l₁, l₂)`. These
  steps use that `E` is alternating and `i`-invariant. For an arbitrary real
  bilinear form, `appellHumbertHermitian E` need not be Hermitian, and a
  transformation law with such a factor need not come from Mumford's data.
  This is why the condition takes the bundled form `F`.

## Statements

- `ComplexAppellHumbertExistenceStatement`: for every `A`, `u` and line bundle
  `L` there are `F : ComplexIntegralAlternatingForm Λ`, `α : Λ → ℂ` and coordinates
  `c : ExponentialCoordinate u L` with `c.IsAppellHumbert F α`.
- `ComplexAppellHumbertWeilStatement`: there is a sign `σ ∈ {1, −1}` such that,
  for every `P : PolarizedFiniteLevel.Prerequisites.{0}`, `A`, `u`, dual
  presentation `W` and ample line bundle `L`, every Appell–Humbert datum
  `(F, α, c)` of `L` satisfies
  `IsComplexWeilForm P u W σ (lineBundleMumford P A W L) F.integralForm`. That
  is, the Weil pairing of `exp(x / n)` with `φ_L(exp(y / n))` equals
  `exp(2πi σ / n) ^ E(x, y)` for all periods `x, y` and every positive `n`.
  The sign is fixed before all data and absorbs the conventions of the
  Library's finite Weil pairing.
- `ComplexAppellHumbertAmplePositiveStatement`: for every ample `L` and every
  Appell–Humbert datum `(F, α, c)` of `L`, `E(i x, x) > 0` for all nonzero
  `x ∈ ℂ^d`. Since `H(x, x) = E(i x, x) + i E(x, x) = E(i x, x)`, this says that
  `H` is positive definite.

The last two statements quantify over all Appell–Humbert data of `L`. By the
uniqueness in the Appell–Humbert theorem, the pair `(H, α)` is determined by
`L`. Two trivializations differ by a nowhere-vanishing holomorphic function `g`,
which changes the factor of automorphy to `e_l(z) g(z + l) / g(z)`. Mumford's
theorem says that canonical factors that differ in this way are equal. So
quantifying over all data is no stronger than speaking of the form of `L`.

## Sources

D. Mumford, *Abelian Varieties* (Tata Institute of Fundamental Research Studies
in Mathematics 5, Oxford University Press, 1970), literature ID
`mumford-abelian-varieties-full-scan`. In this scan, PDF page `p` shows the
printed pages `2p − 10` and `2p − 9`.

- §2, printed p. 19 (PDF p. 14): the correspondence `E = Im H`,
  `H(x, y) = E(i x, y) + i E(x, y)` between Hermitian forms and real alternating
  forms with `E(i x, i y) = E(x, y)`.
- §2, printed p. 20 (PDF p. 15): the lemma on the factor
  `e_u(z) = α(u) e^{π H(z, u) + (π/2) H(u, u)}` with `|α| = 1`, the definition of
  `L(H, α)`, and the Theorem of Appell–Humbert: every line bundle on the complex
  torus `X = V / U` is isomorphic to `L(H, α)` for a uniquely determined
  `(H, α)`, with `Im H` integral on `U`. The proof is on printed p. 21.
- §3, printed pp. 29–30 (PDF pp. 19–20): the identification of sections of
  `L(H, α)` with theta functions, and the Theorem of Lefschetz. When `L` is
  algebraically ample, condition (1) there holds for every positive-dimensional
  complex subtorus. Indeed a power `L^N` is very ample, and its algebraic
  sections are holomorphic sections of `L(H, α)^N` that separate points. The
  theorem then shows that `H` is positive definite.
- §24, Theorem 1 and the computation after it, printed p. 237 (PDF p. 123):
  for `L = L(H, α)` and `E = Im H`, the Weil pairing is
  `ē_n(π(u/n), φ_L π(v/n)) = (e^{2πi/n})^{−E(u, v)}` for periods `u, v`. The
  theorem holds for every line bundle. The statement here asks only for ample
  `L`, and replaces Mumford's sign `−1` by a sign `σ` that also absorbs the
  conventions of the Library's pairing `finiteWeilLevelBilinearMap`.

The statements are derived from these results. They transport Mumford's
complex torus `V / U` to `ℂ^d / Λ` along the actual exponential `u`. The analytic
line bundle of `L` enters only through the coordinates of its algebraic sections.
