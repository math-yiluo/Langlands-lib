# The normalization of a comparison given by a fixed point

Module: `Langlands.Ngo.CameralFixedComparison`, namespace `Langlands.Ngo.CameralValues`.

Setting and notation as in `Langlands.Ngo.CameralFixedValues`. `J = regularCentralizer b ε`
is the regular centralizer over `R = toralInvariants k p.rootDatum`. Fix:

- an `R`-algebra `O` and a point `a₀ ∈ J(O)`;
- a point `u` of the fixed Weil restriction over `O` whose image in `Cover p O` is
  `coverValues p ε O (Cameral.jPoint b ε O a₀)` (hypothesis `hu`);
- a homomorphism of group functors `j` from `J` to `Cameral.fixed k p.rootDatum`. For every
  `R`-algebra `A` and `a' ∈ J(A)`, some `R`-algebra map `c : O → A` carries `a₀` to `a'` and
  `u` to `j(a')` (hypothesis `hj`).

## Results

- `comparison_at_of_values hc hb hχ hε a₀ u hu hj x hx ξ hξ g hg a'`: let `A` be an
  `R`-algebra (compatibly a `k`-algebra). Let `x : B →ₐ[R] A` be a lift with unit root
  discriminant, `ξ` a toral tangent vector at `x`, and `g ∈ G(A)` a point conjugating the toral
  vector of `ξ` to the value of `ε` at `R → A`. Then every `a' ∈ J(A)` maps to `g · t · g⁻¹`
  in `G(A)` for a point `t ∈ T(A)`. The evaluation at `x` of `j(a')` at each character `λ` is
  `λ(t)`. This is the conclusion of `Cameral.IsComparison` for an algebra over `R` given in
  advance, in the form of `Cameral.IsComparison.evalAt`.
- `isComparison_of_values hc hb hχ hε a₀ u hu hj`: `j` satisfies `Cameral.IsComparison`.

## Proofs

`comparison_at_of_values` picks `c` from `hj` and applies `exists_conj_value` to `c`. The
underlying scheme map of the image of `a'` in `G` is rewritten by `jPoint_left_toralBase`
(module `Langlands.Ngo.CameralJPointToral`). The character values are identified through
`fixed_map_val`.

`isComparison_of_values` gives a test `A` with a `k`-algebra map `y : B → A` the
`R`-algebra structure induced by `y`. It then applies `comparison_at_of_values` to `y`, viewed
as an `R`-algebra map. The algebra structure is inlined in the proof term, as in the statement
of `Cameral.IsComparison`.
