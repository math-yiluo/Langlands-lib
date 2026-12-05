# Tangent vectors of a set finite over affine space

The module `Langlands.Analysis.SeveralComplex.FiniteProjectionTangent` shows that, for a closed
set `Y ⊆ ℂ^ι` described by `FiniteProjectionData ι κ` and satisfying the hypotheses of the
Zariski closedness criterion `FiniteProjectionData.mem_of_forall_eval_eq_zero` (module
`Langlands.Analysis.SeveralComplex.FiniteProjectionZariskiClosed`), the polynomials vanishing on
`Y` cut out the tangent space of `Y` at every point where `Y` is a single smooth sheet over
`ℂ^κ`. The declarations are in the namespace `Langlands.Analysis.SeveralComplex`, those about
`D : FiniteProjectionData ι κ` in its sub-namespace `FiniteProjectionData`. Throughout,
`π = polyMap D.P : ℂ^ι → ℂ^κ` is the polynomial projection and `δ = D.δ` the nonzero
polynomial off whose zero set the fibres of `π` over `Y` are regular.

## Origin

The statement is the infinitesimal form of the argument behind the Zariski closedness criterion.
For a linear form `Λ` and `δ(c) ≠ 0`, the product `∏_{y ∈ fibre c} (X - Λ(y))` over the
points of the fibre of `π` over `c` has coefficients `Q_k(c)`. The extension theorem for functions
of polynomial growth gives the polynomials `Q_k` on the whole base. The criterion separates a point
outside `Y` from `Y` by choosing `Λ` and forming `F(y) = ∑_k Q_k(π y) Λ(y)^k`. Here the same
polynomials are differentiated at a point `y₀ ∈ Y`. This tangent-space comparison is used in the
proof that the reduced scheme structure on a Zariski-closed compact complex submanifold is
smooth (Serre, *Géométrie algébrique et géométrie analytique*, §6, Propositions 3 and 4); the
route through the characteristic polynomial is internal to the Library.

## Main results

```lean
theorem FiniteProjectionData.exists_fderiv_eq_mul {n : ℕ} (hcard : Fintype.card κ ≤ n)
    (hdense : ∀ y ∈ D.Y,
      y ∈ closure {y' | y' ∈ D.Y ∧ MvPolynomial.eval (polyMap D.P y') D.δ ≠ 0})
    (hloc : ∀ y ∈ D.Y, MvPolynomial.eval (polyMap D.P y) D.δ ≠ 0 →
      ∃ (u : (Fin n → ℂ) → ι → ℂ) (a : Fin n → ℂ), AnalyticAt ℂ u a ∧ u a = y ∧
        (∀ᶠ a' in 𝓝 a, u a' ∈ D.Y) ∧ Function.Injective (fderiv ℂ u a))
    {y₀ : ι → ℂ} (hy₀ : y₀ ∈ D.Y) {V : Set (ι → ℂ)} (hV : V ∈ 𝓝 y₀)
    (hinj : Set.InjOn (polyMap D.P) (V ∩ D.Y)) (Λ : ι → ℂ)
    (hΛ : ∀ y ∈ D.fiber (polyMap D.P y₀), y ≠ y₀ → ∑ j, Λ j * y j ≠ ∑ j, Λ j * y₀ j) :
    ∃ F : MvPolynomial ι ℂ, (∀ y ∈ D.Y, MvPolynomial.eval y F = 0) ∧ ∃ a : ℂ, a ≠ 0 ∧
      ∀ v, fderiv ℂ (polyMap D.P) y₀ v = 0 →
        fderiv ℂ (fun y => MvPolynomial.eval y F) y₀ v = a * ∑ j, Λ j * v j
```

In words: assume the hypotheses `hdense` and `hloc` of the closedness criterion. Let `y₀ ∈ Y`
have a neighbourhood `V` such that `π` is injective on `V ∩ Y` (a single sheet of `Y` passes
through `y₀`), and let the linear form `Λ(y) = ∑_j Λ_j y_j` take at `y₀` a value different from
its values at the other points of the fibre of `π` through `y₀`. Then some polynomial `F`
vanishing on `Y` has differential at `y₀` equal to `a · Λ`, with `a ≠ 0`, on the kernel of the
differential of `π` at `y₀`.

```lean
theorem FiniteProjectionData.mem_range_fderiv_of_forall_fderiv_eq_zero {n : ℕ}
    (hcard : Fintype.card κ ≤ n)
    (hdense : ∀ y ∈ D.Y,
      y ∈ closure {y' | y' ∈ D.Y ∧ MvPolynomial.eval (polyMap D.P y') D.δ ≠ 0})
    (hloc : ∀ y ∈ D.Y, MvPolynomial.eval (polyMap D.P y) D.δ ≠ 0 →
      ∃ (u : (Fin n → ℂ) → ι → ℂ) (a : Fin n → ℂ), AnalyticAt ℂ u a ∧ u a = y ∧
        (∀ᶠ a' in 𝓝 a, u a' ∈ D.Y) ∧ Function.Injective (fderiv ℂ u a))
    {u : (Fin n → ℂ) → ι → ℂ} {a₀ : Fin n → ℂ} (hu : AnalyticAt ℂ u a₀)
    (huY : ∀ᶠ a in 𝓝 a₀, u a ∈ D.Y)
    (hcover : ∀ U ∈ 𝓝 a₀, ∃ V ∈ 𝓝 (u a₀), V ∩ D.Y ⊆ u '' U)
    (hbij : Function.Bijective (fderiv ℂ (fun a => polyMap D.P (u a)) a₀)) {v : ι → ℂ}
    (hv : ∀ F : MvPolynomial ι ℂ, (∀ y ∈ D.Y, MvPolynomial.eval y F = 0) →
      fderiv ℂ (fun y => MvPolynomial.eval y F) (u a₀) v = 0) :
    v ∈ LinearMap.range (fderiv ℂ u a₀ : (Fin n → ℂ) →ₗ[ℂ] ι → ℂ)
```

In words: let `u : ℂ^n → ℂ^ι` be analytic at `a₀`, map a neighbourhood of `a₀` into `Y`, and
parametrize `Y` near `y₀ = u a₀` in the sense that the image under `u` of every neighbourhood
of `a₀` contains `V ∩ Y` for some neighbourhood `V` of `y₀`; assume that `π ∘ u` has a
bijective differential at `a₀`. If a vector `v ∈ ℂ^ι` is killed by the differential at `y₀` of
every polynomial vanishing on `Y`, then `v` is tangent to `u`: it lies in the range of the
differential of `u` at `a₀`.

## Auxiliary results

- `eval_derivative_prod_X_sub_C`: the derivative of `∏_{x ∈ s} (X - f x)` at the root `f i`
  equals `∏_{x ∈ s, x ≠ i} (f i - f x)`.
- `FiniteProjectionData.exists_coeff_charPoly_eq`: under `hloc` there are polynomials `Q k` on
  `ℂ^κ` with `Q_k(c) = coeff_k (charPoly Λ c)` whenever `δ(c) ≠ 0`. The coefficients are
  analytic off `δ = 0` (`analyticAt_coeff_charPoly`, using openness of `π` on `Y` there,
  `image_mem_nhds_of_param`) and of polynomial growth (`exists_norm_coeff_charPoly_le`), so
  `exists_mvPolynomial_eq_of_analyticAt_of_growth` applies.
- `FiniteProjectionData.eval_derivative_charPoly`: for such `Q` and `δ(c) ≠ 0`, the derivative
  of `charPoly Λ c` at `w` is `∑_{k ≤ degreeBound} Q_k(c) · k · w^(k-1)`.

## Proof

**`exists_fderiv_eq_mul`.** Take `Q` from `exists_coeff_charPoly_eq` and
`F = ∑_{k ≤ E} (Q_k ∘ P) · (∑_j Λ_j X_j)^k` with `E = D.degreeBound`, so that
`F(y) = ∑_k Q_k(π y) Λ(y)^k`. On the dense set of points of `Y` with `δ(π y) ≠ 0`, `F(y)` is the
characteristic polynomial of `Λ` on the fibre through `y`, evaluated at `Λ(y)`, hence zero
(`eval_charPoly_self`); since `{F = 0}` is closed, `F` vanishes on `Y` by `hdense`.

Put `ψ(y) = ∑_k Q_k(π y) · k · Λ(y)^(k-1)`, the derivative in `X` of `∑_k Q_k(π y) X^k` at
`X = Λ(y)`; it is continuous. The main step is `ψ(y₀) ≠ 0`, that is, `Λ(y₀)` is a simple root.
Suppose `ψ(y₀) = 0`. The set `K` of points `y ∈ Y` with `π y` in the closed unit ball around
`c₀ = π y₀` and `y` outside the interior of `V` is compact (`isCompact_preimage`), so its image
under `y ↦ (π y, Λ(y))` is closed. It does not contain `(c₀, Λ(y₀))`: a point of `K` over `c₀`
is not `y₀` (which is interior to `V`) and so has a different `Λ`-value by `hΛ`. This gives
`η ∈ (0, 1]` such that `|Λ(y) - Λ(y₀)| ≥ η` for all `y ∈ K` with `|π y - c₀| < η`. By `hdense`
choose `y' ∈ Y ∩ V` with `δ(π y') ≠ 0` so close to `y₀` that `|ψ(y')| < (η/2)^E`,
`|π y' - c₀| < η` and `|Λ(y') - Λ(y₀)| < η/2`. With `c' = π y'`, `eval_derivative_charPoly` and
`eval_derivative_prod_X_sub_C` give `ψ(y') = ∏_{y ∈ fibre c', y ≠ y'} (Λ(y') - Λ(y))`. Each
other point `y` of the fibre lies outside `V` (by injectivity of `π` on `V ∩ Y`), hence in `K`,
so `|Λ(y) - Λ(y₀)| ≥ η` and `|Λ(y') - Λ(y)| ≥ η/2`. As the fibre has at most `E` points
(`card_fiber_le`) and `η/2 ≤ 1`, `|ψ(y')| ≥ (η/2)^E`, a contradiction.

Finally the derivative of `F` at `y₀` is computed by the product and chain rules: the terms
through the differential of `π` vanish on vectors `v` with `dπ(y₀) v = 0`, leaving
`dF(y₀) v = ψ(y₀) · Λ(v)`. So `a = ψ(y₀)` works.

**`mem_range_fderiv_of_forall_fderiv_eq_zero`.** Let `g = π ∘ u`. Since `dg(a₀)` is a
bijection and `g` is analytic, `g` has a strict derivative that is a linear equivalence, and the inverse function
theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`) makes `g` injective on a neighbourhood
`U₀` of `a₀`. By `hcover` there is a neighbourhood `V` of `y₀` with `V ∩ Y ⊆ u(U₀ ∩ u⁻¹ Y)`,
and then `π` is injective on `V ∩ Y`.

Choose `w` with `dg(a₀) w = dπ(y₀) v` and set `v' = v - du(a₀) w`; by the chain rule
`dπ(y₀) v' = 0`. For a polynomial `F` vanishing on `Y`, `F ∘ u` vanishes near `a₀`, so
`dF(y₀) ∘ du(a₀) = 0` and therefore `dF(y₀) v' = dF(y₀) v = 0`. For every linear form `Λ`
separating `y₀` from the other points of its fibre, `exists_fderiv_eq_mul` provides `F` with
`0 = dF(y₀) v' = a · Λ(v')` and `a ≠ 0`, so `Λ(v') = 0`.

The fibre over `c₀` is finite, so some `Λ₀` separates `y₀` (`exists_linear_separating`). For a
coordinate `i`, the forms `Λ₀ + t e_i` still separate `y₀` for all `t` outside the finite set
of values `(Λ₀(y₀) - Λ₀(y)) / (y_i - y₀_i)` over the fibre points `y` with `y_i ≠ y₀_i`; pick
such a `t ≠ 0`. Then `0 = (Λ₀ + t e_i)(v') = Λ₀(v') + t v'_i = t v'_i`, so `v'_i = 0`. Hence
`v' = 0` and `v = du(a₀) w`.
