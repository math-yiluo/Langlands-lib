# The multiplicity-one step of the two-place character identity

The module `Langlands.JacquetLanglands.TransferInputs.MultiplicityOne` proves
an abstract form of the argument of Deligne–Kazhdan–Vignéras §B.1.f: an
identity between a product of two functions and a sum, with positive integer
multiplicities, of products of linearly independent functions has exactly one
term, of multiplicity one, when every expansion of each factor has
coefficients of total squared absolute value `1`. The module is pure algebra;
it mentions no representations.

## `sum_sq_multiplicity_eq_one`

Data: relations `R₁ : X → X' → Prop` and `R₂ : Y → Y' → Prop`, functions
`A : X → ℂ`, `B : Y → ℂ`, a finite type `Q` with functions `χ q : X' → ℂ`,
finite types `K q` with functions `ψ q k : Y' → ℂ`, multiplicities
`m q k : ℕ`, all positive, and one index `(q₀, k₀)`. Hypotheses:

- `hind₁`: if `∑ q, c q * χ q x' = 0` whenever `R₁ x x'`, then `c = 0`;
- `hind₂`: for each `q`, if `∑ k, c k * ψ q k y' = 0` whenever `R₂ y y'`, then
  `c = 0`;
- `hid`: `A x * B y = ∑ q, χ q x' * ∑ k, m q k * ψ q k y'` whenever `R₁ x x'`
  and `R₂ y y'`;
- `hnorm₁`: if `A x = ∑ q, a q * χ q x'` whenever `R₁ x x'`, then
  `∑ q, ‖a q‖ ^ 2 = 1`;
- `hnorm₂`: for each `q`, if `B y = ∑ k, b k * ψ q k y'` whenever `R₂ y y'`, then
  `∑ k, ‖b k‖ ^ 2 = 1`.

Conclusion: `∑ q, ∑ k, (m q k : ℝ) ^ 2 = 1`.

Proof. Write `S_q(y') = ∑ k, m q k ψ q k y'`. By `hind₂` at `q₀` (the
coefficient `m q₀ k₀` is not zero) some `R₂ y₀ y₀'` has `S_{q₀}(y₀') ≠ 0`; by
`hind₁` some `R₁ x₀ x₀'` has `∑ q, χ q x₀' S_q(y₀') ≠ 0`, so `B y₀ ≠ 0` by
`hid`. Then `A x = ∑ q, a q χ q x'` along `R₁` with `a q = S_q(y₀') / B y₀`,
and `hnorm₁` gives `∑ q, ‖a q‖² = 1`. For `R₂ y y'`, `hid` and this expansion
give `∑ q, (a q B y − S_q(y')) χ q x' = 0` along `R₁`, so `a q B y = S_q(y')`
by `hind₁`. If `a q ≠ 0`, then `B y = ∑ k, (m q k / a q) ψ q k y'` along `R₂`,
and `hnorm₂` gives `∑ k, m q k² = ‖a q‖²`. If `a q = 0`, then `S_q` vanishes
along `R₂`, so every `m q k` is zero by `hind₂`; as they are positive, `K q`
is empty and both sides are `0`. Summing over `q` gives the conclusion.

## `eq_single_of_sum_sq_multiplicity_eq_one`

If positive integers `m q k` have `∑ q, ∑ k, (m q k)² = 1` (in `ℝ`), then every
element `⟨q, k⟩` of the sigma type equals `⟨q₀, k₀⟩` and `m q₀ k₀ = 1`: two
distinct elements would contribute at least `2`, and the single remaining
square is `1`.

## Source

P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres
centrales simples p-adiques*, in *Représentations des groupes réductifs sur
un corps local*, Hermann, 1984, registered as
`bdkv-1984-representations-local-field`, §B.1.f, printed p. 81 (PDF p. 85):
"Les formules d'orthogonalité des caractères … jointes à l'inégalité de
Schwartz montre que la somme ne contient qu'un terme avec multiplicité
N(π') = 1". The module isolates the algebra of that step; the orthogonality
relations enter as the hypotheses `hnorm₁`, `hnorm₂`, and the step is carried
out place by place instead of on the product group.
