# Operators satisfying the linear relations among matrix coefficients

Module `Langlands.Representation.Archimedean.CoefficientClosure` (namespace
`Langlands.Archimedean`) introduces, for a representation `ρ : G →* (E →L[ℂ] E)` of a group on a
complex Hilbert space, the set of bounded operators that satisfy every finite linear relation
among the matrix coefficients of `ρ`, and shows that operator identities pass from group
operators to this set.

## The set

`coefficientClosure ρ` is the set of `T : E →L[ℂ] E` such that for every finite type `J` and
families `x y : J → E`,
`(∀ g, ∑ⱼ ⟪y j, ρ g (x j)⟫ = 0) → ∑ⱼ ⟪y j, T (x j)⟫ = 0`.

Since the weak-operator continuous linear functionals on `E →L[ℂ] E` are exactly the finite sums
`T ↦ ∑ⱼ ⟪y j, T (x j)⟫`, this set is the weak-operator closure of the span of `ρ(G)`. The module
neither states nor uses this description; it works with the closure properties below.

## Results

- `map_mem_coefficientClosure`, `one_mem_coefficientClosure`, `zero_mem_coefficientClosure`,
  `add_mem_coefficientClosure`, `smul_mem_coefficientClosure`: `ρ g`, `1`, `0` lie in the set, and
  it is closed under addition and scalar multiplication.
- `mul_mem_coefficientClosure`: closed under composition (move `S` to the other side of the inner
  product as `S.adjoint`, and use that relations are stable under right translation by `g`).
- `adjoint_mem_coefficientClosure`: if every `ρ g` preserves inner products, the set is closed
  under adjoints (`⟪ρ g u, v⟫ = ⟪u, ρ g⁻¹ v⟫` and complex conjugation of the relation).
- `sum_smul_apply_eq_zero_of_mem_coefficientClosure` (**vector form**): if
  `∑ⱼ cⱼ • Lⱼ (ρ g (vⱼ)) = 0` for all `g`, with bounded operators `Lⱼ`, then the same holds with
  `ρ g` replaced by any `T` in the set (pair with an arbitrary vector `z` and move `cⱼ Lⱼ` across
  the inner product).
- `sum_prod_eq_zero_of_coefficientClosure`: a signed sum of ordered products
  `∑ⱼ cⱼ • ∏ₖ Lⱼₖ · X(uⱼ(k)) · Mⱼₖ` (each `uⱼ` a permutation of `Fin r`) that vanishes whenever all
  `X i` are group operators `ρ (g i)` also vanishes whenever all `X i` lie in
  `coefficientClosure ρ`. The proof replaces the group operators one slot at a time (induction
  over the set of replaced slots), using the vector form at each step.
- `interleavedAlternation_corner_eq_zero_of_coefficientClosure`: if
  `interleavedAlternation (fun i => P * ρ (b i) * Q) (fun i => P * ρ (a i) * Q) = 0` for all
  `a b : Fin r → G`, then
  `interleavedAlternation (fun i => P * Y i * Q) (fun i => P * X i * Q) = 0` for all `X Y` with
  values in `coefficientClosure ρ`. (`interleavedAlternation Y X` is the Library's signed sum
  `∑_σ sign σ • ∏ᵢ X (σ i) * Y i`.) Both slots are replaced in turn by
  `sum_prod_eq_zero_of_coefficientClosure`.
- `mem_coefficientClosure_of_integral`: an operator `A` with
  `A x = ∫ w(a) • ρ (p a) x dm(a)` (Bochner integrals, integrable for every `x`) lies in
  `coefficientClosure ρ`, by moving the finite sum of inner products inside the integral.
- `continuous_action_of_inner_preserving`: a representation by inner-product-preserving operators
  whose orbit maps `g ↦ ρ g x` are continuous is jointly continuous in `(g, x)`.

## Provenance

The slot-by-slot replacement in `sum_prod_eq_zero_of_coefficientClosure` and
`interleavedAlternation_corner_eq_zero_of_coefficientClosure` follows the proof of the Library's
`Langlands.Archimedean.interleavedAlternation_corner_eq_zero_of_group_operators` in
`Langlands.Representation.Archimedean.UnitaryOperatorIdentityDensity`, which assumes that `ρ` is
topologically irreducible and uses the density of the span of `ρ(G)` on finite tuples of vectors.
Here that density statement is replaced by the defining property of `coefficientClosure ρ`, so no
irreducibility is needed. The corresponding passage of Knapp's proof of Theorem 8.1 (A. W. Knapp,
*Representation theory of semisimple groups: an overview based on examples*, 1986, step (4),
printed p. 207, PDF p. 221) passes the identity (8.6) from the algebra `E π(C_com(G)) E` to
`L(S) = E L(V) E` by strong density of `π(C_com(G))` in `L(V)` for irreducible `π` (Lemma 8.3).
