# Proof of Moore's theorem for continuous bilinear archimedean Steinberg symbols

The module `Langlands.KTheory.ArchimedeanMooreSymbolProof` proves the theorem
`Langlands.KTheory.archimedeanMooreSymbol : ArchimedeanMooreSymbolStatement.{u}`,
the proposition `Langlands.KTheory.ArchimedeanMooreSymbolStatement` of the module
`Langlands.KTheory.ArchimedeanMooreSymbolStatement`, for every universe level `u`
of the coefficient group. It adds no hypothesis. For every commutative
topological group `A` that is Hausdorff, locally compact and separable:

1. every Steinberg symbol `s : SteinbergSymbol ℝ A` for which
   `fun p : ℝˣ × ℝˣ ↦ s p.1 p.2` is continuous equals
   `f (realQuadraticHilbertSymbol a b)` for all `a b : ℝˣ`, for exactly one
   homomorphism `f : rootsOfUnity 2 ℝ →* A`;
2. every Steinberg symbol `s : SteinbergSymbol ℂ A` for which
   `fun p : ℂˣ × ℂˣ ↦ s p.1 p.2` is continuous has `s a b = 1` for all
   `a b : ℂˣ`.

Besides bimultiplicativity, the proof uses one law of Steinberg symbols, skew
symmetry `s a b * s b a = 1`. It imports this as `SteinbergSymbol.mul_swap` from
the module `Langlands.KTheory.MilnorK2Laws`. Of the hypotheses on `A` the proof
uses only `T2Space A`: in a Hausdorff space the set where two continuous maps
agree is closed. Local compactness, separability and continuity of the group
operations of `A` are not used.

All auxiliary declarations of the module are private; the only exported
declaration is `archimedeanMooreSymbol`.

## Elementary consequences of bimultiplicativity

`symbolLeft s b` and `symbolRight s a` are `s` with one argument fixed, as
homomorphisms `Fˣ →* A`; they give `s (a ^ n) b = s a b ^ n`, the analogous
rule in the second argument, and the same for integer powers.

- `symbol_eq_one_of_pow_eq_one`: if `a ^ n = 1`, then
  `s a (c ^ n) = s a c ^ n = s (a ^ n) c = 1`.
- `symbol_eq_one_of_swap`: if `s b a = 1`, then `s a b = 1`, by
  `SteinbergSymbol.mul_swap`.

## One-parameter subgroups

`symbol_on_real_parameter_eq_one` concerns a field `F` with a topology, a
homomorphism `e : Multiplicative ℝ →* Fˣ` such that `t ↦ e t` is continuous,
and a symbol `s` that is jointly continuous with values in a Hausdorff group.
It proves `s (e x) (e y) = 1` for all real `x, y`.

1. **Diagonal.** Put `z = e (t/2)`, so `z ^ 2 = e t`. Skew symmetry with
   `a = b = z` gives `s z z ^ 2 = 1`. Then `s (z ^ 2) z = s z z ^ 2 = 1`, hence
   `s (e t) (e t) = s (z ^ 2) (z ^ 2) = s (z ^ 2) z ^ 2 = 1`.
2. **Rational multiples.** Let `y ≠ 0` and `q = m/d` rational with `d > 0`
   (`q.num` and `q.den` in Lean). With `w = e (y/d)` one has
   `e (q y) = w ^ m` and `e y = w ^ d`, so
   `s (e (q y)) (e y) = (s w w ^ m) ^ d = 1` by the diagonal case.
3. **Density.** The map `t ↦ s (e (t y)) (e y)` is continuous, by joint
   continuity of `s` and continuity of `e`. Since `A` is Hausdorff, the set
   where it equals `1` is closed (`isClosed_eq`). It contains the rationals, which
   are dense in `ℝ` (`Rat.denseRange_cast`), so it is all of `ℝ`.
4. For `y ≠ 0` take `t = x / y`. For `y = 0` the second argument is `e 0 = 1`
   and `s (e x) 1 = 1`.

## The real clause

`realExpUnits` is the real exponential as a continuous homomorphism
`(ℝ, +) → ℝˣ`, and a positive unit `a` equals `realExpUnits (log a)`
(`realExpUnits_log`, from `Real.exp_log`).

`real_symbol_eq_one_of_pos`: if `a > 0`, then `s a b = 1` for every `b`.
For `b > 0` this is the one-parameter lemma at `x = log a`, `y = log b`. The
unit `a` is the square of the unit `√a` (`Real.sq_sqrt`) and `(-1) ^ 2 = 1`, so
`s (-1) a = 1` by `symbol_eq_one_of_pow_eq_one`, and `s a (-1) = 1` by
`symbol_eq_one_of_swap`. For `b < 0` write `b = (-1) (-b)` with `-b > 0`.

`real_symbol_factors` proves the real clause. Let `f` be the restriction of
`z ↦ s z (-1)` to `rootsOfUnity 2 ℝ`. Let `sign c` be `-1` if `c < 0` and `1`
otherwise, so `c / sign c > 0`. Writing `a = (a / sign a) · sign a`, and the
same for `b`, bimultiplicativity, `real_symbol_eq_one_of_pos` and
`symbol_eq_one_of_swap` give `s a b = s (sign a) (sign b)`. The four sign cases
are then checked against `realQuadraticHilbertSymbol_apply`: the value is
`s (-1) (-1) = f realQuadraticNegOne` when both are negative (using that the
unit underlying `realQuadraticNegOne` is `-1`), and `1` otherwise, since
`s 1 c = s c 1 = 1`. For uniqueness, `realQuadraticHilbertSymbol` takes the value
`1` at `(1, 1)` and the value `-1` at `(-1, -1)`, and these are the two elements
of `rootsOfUnity 2 ℝ` (`sq_eq_one_iff`); so every element of
`rootsOfUnity 2 ℝ` is a value of the symbol, and any `g` with the same
factorization agrees with `f` on every element (`MonoidHom.ext`).

## The complex clause

The module uses three parametrized families of complex units:
`complexExpUnits`, the exponential `(ℂ, +) → ℂˣ`; `complexRadialUnits`, the
homomorphism `(ℝ, +) → ℂˣ`, `t ↦ exp t`; and `complexCircleUnits t = exp (2πit)`.
All three are continuous (`Units.isEmbedding_val₀` reduces this to continuity
of the underlying complex-valued maps).

- `complexCircleUnits_rat_pow`: for rational `q`, the point
  `exp (2πiq)` raised to the power `q.den` is `exp (2πi · q.num) = 1`
  (`Complex.exp_int_mul_two_pi_mul_I`).
- `complexUnits_pow_surjective`: for `n ≠ 0` every complex unit `a` is the
  `n`-th power of `exp (log a / n)` (`Complex.exp_log`).
- `complex_symbol_on_circle_eq_one`: `s (exp (2πit)) b = 1` for real `t` and
  every unit `b`. For rational `t = q`, write `b = r ^ q.den`; then
  `symbol_eq_one_of_pow_eq_one` applies. The map `t ↦ s (exp (2πit)) b` is
  continuous, so the closed-set and density argument extends this to all
  real `t`.
- `complexUnits_radial_mul_circle`: every complex unit `a` is
  `exp (log |a|) · exp (2πi · arg a / 2π)`, from `Complex.exp_log`.

`complex_symbol_eq_one` proves the complex clause. Write `a = ρ_a ω_a` and
`b = ρ_b ω_b` with radial factors `ρ` and circle factors `ω`. Expanding
bimultiplicatively, the term `s ω_a b` vanishes by
`complex_symbol_on_circle_eq_one`, the term `s ρ_a ω_b` vanishes by the same
lemma and `symbol_eq_one_of_swap`, and `s ρ_a ρ_b = 1` by the one-parameter lemma
for `complexRadialUnits`.

## The theorem

`archimedeanMooreSymbol` introduces `A` and its instances and returns the pair
of the real and complex clauses.

## Relation to the sources

Moore's Definition 3.1 (p. 169) defines the set `S(A)` of continuous Steinberg
cocycles; he notes on p. 171 that for bilinear cocycles his conditions (1)–(4)
reduce to one identity, and the Markdown page of
`Langlands.KTheory.ArchimedeanMooreSymbolStatement` explains why the bilinear
elements of `S(A)` are the jointly continuous Steinberg symbols. On p. 170 he
defines the sign cocycle `b₀` and the subgroups `S₀(A)`, and Theorem 3.2
(pp. 171–172) states `S₀(A) = S(A)` for `k = ℝ` and `k = ℂ`.

Moore's proof differs from the Lean proof. By Lemma 3.3 (p. 171) he reduces to
circle-valued cocycles: composing with the characters of `A`, which separate
the points of `A`, and dualizing. He then shows `H²(k*, T) = 0` (Lemma 3.4, pp. 171–172),
writing `k*` as the product of the additive reals with a cyclic group of order
two or with the circle. Hence a cocycle in `S(T)` is trivial, so symmetric, and
with his Lemma 3.2 it is trivial on squares. By Lemma 3.5 (p. 172) it depends
only on square classes, which gives the result for `ℂ`, where every unit is a
square, and for `ℝ`, where the square classes are the signs. The Lean proof
keeps the decomposition of `k*` into a one-parameter subgroup and a compact part
and the role of squares and roots. It does not use duality or cohomology.
Joint continuity, skew symmetry and density of `ℚ` in `ℝ` make the symbol
trivial on each one-parameter subgroup. Bimultiplicativity and divisibility then
handle the signs and the circle directly in `A`. This is why the proof needs
only that `A` is Hausdorff.

## Sources

- C. C. Moore, *Group extensions of p-adic and adelic linear groups*,
  Publications Mathématiques de l'IHÉS 35 (1968), 5–70, §3: Definition 3.1 on
  p. 169, the cocycle `b₀` and `S₀(A)` on p. 170, the remark on bilinear
  cocycles, Lemma 3.3 and the statement of Theorem 3.2 on p. 171, and the end of
  its proof (Lemmas 3.4 and 3.5) on p. 172. These are the page numbers printed
  at the foot of the pages (PDF pp. 13–16 of the registered copy). Literature ID
  `moore-1968-group-extensions`, SHA-256
  `dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`.
- John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971), §11: skew symmetry `c(x, y) = c(y, x)⁻¹` of a Steinberg
  symbol, printed pp. 94–95 (PDF pp. 98–99). Literature ID
  `milnor-1971-introduction-algebraic-k-theory`, SHA-256
  `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
