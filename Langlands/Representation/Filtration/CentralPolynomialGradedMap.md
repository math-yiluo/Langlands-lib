# A nonzero graded map separated by a central element

Module `Langlands.Representation.Filtration.CentralPolynomialGradedMap`, namespace
`Langlands.CentralEigenspaceSplitting`.

## Setting

`k` is a field, `G` a monoid, `A : Rep k G` a representation, and
`s : ObjectRepFiltration A n` a finite filtration `0 = A₀ ⊆ A₁ ⊆ ⋯ ⊆ Aₙ = A` by
subrepresentations with graded pieces `s.gradedRepresentation j = A_{j+1}/A_j`.

## Main result

**`exists_gradedMap_ne_zero`.** Let `z ∈ G` be central, `j₀` an index such that the graded piece
`j₀` is nonzero and `z` acts on it by a scalar `c`. Suppose that for every `j ≠ j₀` a polynomial
`p j` annihilates the action of `z` on the graded piece `j` and `(p j)(c) ≠ 0`. Then there is an
intertwiner `ψ : A → (graded piece j₀)` and a vector `v` with `ψ v ≠ 0`.

The construction combines two operations. The product of the polynomials of the pieces above the distinguished one, evaluated at the
central element, carries `A` into the step `A_{j₀+1}` and acts on the distinguished graded piece
by a nonzero scalar. The projection `A_{j₀+1} → A_{j₀+1}/A_{j₀}` then quotients out the lower
step `A_{j₀}`. The construction does not use the polynomials of the pieces below `j₀`, although
the statement assumes them for every `j ≠ j₀`.

The module `Langlands.Covering.KazhdanPatterson.KPOppositeGenericCore` uses this construction to
carry out explicitly the generic separation of central characters in Bernstein–Deligne–Kazhdan,
*Trace Paley–Wiener theorem for reductive p-adic groups* (J. Analyse Math. 47, 1986),
Lemma 5.4(iii), whose proof infers the generic Hom dimension from that separation.
Kaplan–Lapid–Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local field*
(Represent. Theory 27, 2023), proof of Proposition 5.2(5), invoke that lemma for covers of
`GL_r`.

## Proof

Let `Φ = ∏_{j > j₀} p j` (`intervalProd p (j₀ + 1) n`). By `aeval_intervalProd_mem`, `Φ(z)`
maps `A` into `A_{j₀+1}`: descending from `Aₙ`, each factor `p j` with `j > j₀` maps `A_{j+1}`
into `A_j` because it kills the graded piece `j` (`aeval_mem_of_graded`). Composing `Φ(z)` with
the projection `A_{j₀+1} → A_{j₀+1}/A_{j₀}` gives an intertwiner `ψ`, since `z` is central
(`aeval_central_apply`). To see `ψ ≠ 0`, take a nonzero class `q` in the graded piece `j₀`
and a lift `v ∈ A_{j₀+1}`. Then `ψ v` is `Φ(c) · q` because `z` acts on that piece by `c`.
`Φ(c)` is nonzero by `eval_intervalProd_ne_zero`.

## Auxiliary lemmas

- `intervalProd`, `intervalProd_of_le`, `intervalProd_succ`, `eval_intervalProd_ne_zero`:
  products of the polynomials `p j` over an interval of indices and their values at `c`.
- `aeval_mem_of_graded`, `aeval_intervalProd_mem`: polynomials killing graded pieces lower the
  filtration step.
- `aeval_map_apply`: if `L ∘ S = T ∘ L` for linear maps then `L (P(S) v) = P(T) (L v)`.
- `aeval_eq_zero_of_injective_linearMap`: if moreover `L` is injective and `P(T) = 0` then
  `P(S) = 0`.
- `aeval_comp_smul_eq_zero`: if `P(T) = 0` and `c ≠ 0` then `P(c⁻¹ X)` kills `c • T`.
- `aeval_central_apply`: a polynomial in a central element commutes with the action.
