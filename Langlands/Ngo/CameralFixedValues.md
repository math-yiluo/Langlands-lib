# The character values of the toral part as a point of the fixed Weil restriction

Module: `Langlands.Ngo.CameralFixedValues`, namespace `Langlands.Ngo.CameralValues`.

Setting: as in `Langlands.Ngo.CameralCharacterValues`. `k` is a field, `G` an affine group
scheme over `Spec k` with split pinning `p` and maximal torus `T`. `b` represents the adjoint
action, `χ` is a characteristic map and `ε` a Kostant section. Write `X` for the character
lattice of `T`, `B = toralAlgebra k X`, `R = toralInvariants k p.rootDatum`, and `W` for the
Weyl group. `O` is a commutative `R`-algebra (compatibly a `k`-algebra). `Cover p O` is the
localization of `B ⊗[R] O` at the root discriminant, and `coverValues p ε O a` are the
character values of the toral part of `a ∈ G(O)` in `Cover p O`. The fixed Weil restriction
`Cameral.fixed k p.rootDatum` sends `O` to the `W`-equivariant homomorphisms
`X → (B ⊗[R] O)ˣ`.

This module carries out Ngô, *Le lemme fondamental pour les algèbres de Lie*, 2.4.2, in the split
case: the character values of the toral part give a point of the fixed Weil restriction.

## Results

- `fixed_map_val f u l`: the fixed Weil restriction changes coefficients along `f : O → O'`
  by `id_B ⊗ f` (definitional).
- `map_eq_pairMap f z`: `id_B ⊗ f` agrees with `pairMap p f` as a map of sets.
- `exists_fixed hc hb hχ hε ha m hmul`: let `O` be flat over `R`, and let `a ∈ G(O)` fix the
  value of the section at `R → O`. Then there is a point `u` of the fixed Weil restriction over
  `O` whose image in `Cover p O` is `coverValues p ε O a`. Moreover, let
  `m : O → O ⊗[R] O` be such that `a` maps under `m` to the product of its images under the
  two inclusions. Then `u` maps under `m` to the product of its images under the two
  inclusions, so `u` is group-like for `m`.
- `exists_conj_value hc hb hχ hε a₀ u hu x hx ξ hξ g hg c`: let `a₀ ∈ J(O)`, where
  `J = regularCentralizer b ε`, and let `u` be as in `exists_fixed` for
  `a = Cameral.jPoint b ε O a₀`. Let `A` be an `R`-algebra. Let `x : B → A` be a lift whose
  root discriminant is a unit. Let `ξ` be a toral tangent vector at `x`, and `g ∈ G(A)` a point
  that conjugates the toral vector of `ξ` to the value of `ε` at `x`. Let `c : O → A` be an
  `R`-algebra map. Then the image of `a₀` in `G(A)` under `c` is `g · t · g⁻¹` for a point
  `t ∈ T(A)`. For every character `λ`, the value `λ(t)` is the evaluation at `x` of the image
  of `u` under `c`.

## Proofs

`exists_fixed` takes the values `v` from `exists_values` (module
`Langlands.Ngo.CameralCharacterValues`), which uses flatness. Their `W`-equivariance is
`values_weyl` (module `Langlands.Ngo.CameralWeylValues`). The group-like identity is the one
from `exists_values`, transported along `map_eq_pairMap`.

`exists_conj_value` evaluates along `φ = x ⊗ c : B ⊗[R] O → A`. The point `a₀` gives
`a = Cameral.jPoint b ε O a₀`, which fixes the value of the section
(`Cameral.exists_jPoint_iff`). `exists_isToralPart` gives a toral part `t`, at `x`, of the
image `c(a)` of `a`. By the definition of a toral part (`IsToralPart`), `c(a) = g t g⁻¹` for
the conjugator `g`. `Cameral.jPoint_map` identifies `c(a)` with the image of `c(a₀)`. `value_eq_of_algebraMap` identifies `λ(t)` with
`φ(u(λ))`, and `φ(u(λ))` is the evaluation at `x` of `(id_B ⊗ c)(u(λ))`.
