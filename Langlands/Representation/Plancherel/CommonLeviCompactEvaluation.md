# Evaluation in the fixed compact coefficient picture

This internal module compares Levi-normalized coefficients written in two
compact pictures of the same parabolic induction. The pictures differ only in
how the parabolic subgroup, its Levi subgroup and its radical are presented.
The comparison is the coordinate bookkeeping used when Waldspurger,
*La formule de Plancherel pour les groupes p-adiques*, V.1.1 (printed
pp. 289–292) and VI.4.1(ii) formula (6) (printed p. 310) pass between
presentations of one Levi subgroup. It adds no analytic input of its own.

## Extension of a compact section

Let `d` present a closed parabolic `P` as a semidirect product of a Levi `M`
and a closed unimodular radical `U`, with `P K = H` for a compact open `K`.
For an unramified character `z` and an inducing representation `A`,
`compactExtensionEval d … z A x` evaluates at `x` the Levi-normalized induced
section whose restriction to `K` is the given compact section. It is the
inverse of `unramifiedLeviInductionCompactEquiv`, followed by evaluation at
`x`. At `x = p k` its value is the closed half-modulus of `p`, times the
character `z` at the Levi projection of `p`, times the action of `A` at that
projection on the compact value at `k`. This is the private
`compactExtensionEval_mul`.

## Comparison of two presentations

Suppose two parabolics `P = Q` and radicals `U = V` are equal. Suppose also
that a continuous isomorphism `e : N ≃ₜ* M` is the identity on ambient points.
Let `E` be an equivalence of the pullback of `A` along `e` with `B`. Let `L` be
an equivalence of the pullback of the smooth dual of `A` with the smooth dual
of `B`. The predicate `PreservesPairing e A B E L` says that the canonical
pairing is preserved: `(L l) (E v) = l v` for every vector `v` and every
smooth functional `l`.

For linear maps `f` into `A` and `f'` into `B`, and a linear equivalence `R`
between their sources, the predicate `IntertwinesAlong e A B E R f f'` says
`f' (R v) = E (f v)` for every `v`. `IntertwinesAlong.of_factor` obtains it
through a factorization: if `f' = g' ∘ T`, `T ∘ R = R₂ ∘ T₀`, `g ∘ T₀ = f` and
`g`, `g'` are intertwined along `R₂`, then `f`, `f'` are intertwined along `R`.

`coefficientTensorMap_map_of_preservesPairing` is the Levi-level version of
this invariance. Let `f`, `g` be linear maps into `A` and its smooth dual, and
let `f'`, `g'` be linear maps into `B` and its smooth dual. Suppose
`R`, `S` are linear equivalences between their sources with
`IntertwinesAlong e A B E R f f'` and
`IntertwinesAlong e A.contragredient B.contragredient L S g g'`, that is,
`f' ∘ R = E ∘ f` and `g' ∘ S = L ∘ g`. Then the matrix coefficient of `B` built from
`(f' ⊗ g')((R ⊗ S) t)` at `m` equals the matrix coefficient of `A` built from
`(f ⊗ g) t` at `e m`. On a pure tensor `v ⊗ l` both sides are
`(g l)(A(e m) (f v))`: `E` intertwines the action of `m` on `B` with the
action of `e m` on `A`, and `L`, `E` preserve the pairing. Both sides are
additive in `t`, so the identity extends to all tensors.

The coordinate change on compact sections first applies
`compactPictureComparisonOfEq` for the equal parabolics and radicals. It then
applies `compactPictureReindex` along `E`, and along `L` on the dual factor.
The abbreviation `compactEqualPairReindex` is this composite, with domain and
codomain stated as the two compact pictures.

- `compactExtensionEval_equalPairReindex`: at trivial unramified characters,
  extending the transported section and evaluating at `x` gives `E` of the
  extension of the original section at `x`. The proof substitutes the
  equalities and reduces `e` to the identity. It then factors `x = p k` and
  uses the compact evaluation formula
  `DynamicCommonLeviCompact.compactEvalLinear_equalPairReindex`. Finally `E`
  intertwines the actions at the Levi projection of `p`.
- `compactCoefficient_equalPairReindex`: let `C` and `C'` be linear maps on
  the compact tensors of the two presentations. Suppose that on pure tensors
  each sends `f ⊗ l` to the function whose value at `x` is
  \[
    \int_K \langle l(k), \tilde f(kx) \rangle \, dk .
  \]
  Here `l(k)` is the compact value of the dual section and `\tilde f` is the
  extension of the primal section at the trivial character. Suppose also that
  `PreservesPairing e A B E L` holds. Then `C'` of the transported tensor is
  `C` of the original tensor. The proof checks this on pure tensors and
  extends by linearity (the private `tensorMap_preserves_coefficients` and
  `integratedTensorMap_preserves_coefficients`). On pure tensors the
  integrands agree pointwise by the two evaluation formulas and the preserved
  pairing.
- `compactCoefficient_equalPairReindex_comp` states the same identity as an
  equality of linear maps, `C'.comp (TensorProduct.map …) = C`.
- `compactExtensionEval_intertwinesAlong` restates
  `compactExtensionEval_equalPairReindex` as `IntertwinesAlong` along
  `compactEqualPairReindex`, and `compactEvalLinear_intertwinesAlong` does the
  same for evaluation of compact sections at a point `k` of `K`.

## The Levi-normalized coefficient of the actual group

The section `Coefficient` specializes this to the rational points of a
connected reductive group, with the parabolic, Levi and radical of a dynamic
cocharacter. `dynamicCompactExtensionEval` is `compactExtensionEval` for the
common decomposition with the Levi norm characters.
`compactFiberCoefficient` is the Levi-normalized coefficient map
`CompactInduction.leviCoefficientMap`, read on the fixed compact tensor
`compactFiber` through the inverse of `compactTensorEquiv`. By
`compactFiberCoefficient_tmul`, on a pure compact tensor `f ⊗ l` its value at
`x` is the integral over `K` (for `CompactInduction.measure`) of `l` at `k`
paired with `dynamicCompactExtensionEval` of `f` at `k x`. The proof cancels
the compact equivalences of both factors and applies
`CompactInduction.leviCoefficientMap_tmul`.

`compactFiberCoefficient_equalPairReindex` takes two cocharacters `χ, ξ` with
the same centralizer and two further cocharacters `ψ, φ` with that
centralizer, equal parabolics and equal radicals. At trivial unramified
parameters, and with `PreservesPairing` for the inducing equivalences `E`
and `L` over `leviChange ξ χ`, it gives an equality of linear maps. The
coefficient map for `(ξ, φ, B)`, composed with the tensor product of the
primal and dual coordinate changes, equals the coefficient map for
`(χ, ψ, A)`. It is `compactCoefficient_equalPairReindex_comp`, with both
coefficient formulas supplied by `compactFiberCoefficient_tmul`. The
statement is an equality of linear maps rather than of their values, and it
names the Levi subgroups `levi χ` and `levi ξ` explicitly in
`compactPictureReindex`. In this form Lean's kernel checks it quickly by
comparing arguments. A pointwise statement would make the kernel unfold the
coercion of the linear maps.

`dynamicCompactExtensionEval_intertwinesAlong` and
`dynamicCompactEvalLinear_intertwinesAlong` are the two intertwining
statements of the previous section in this setting, along the primal
coordinate change. The first holds at trivial unramified parameters for the
extension evaluated at a point `x` of `G(F)`, the second for evaluation at a
point of `K`.
