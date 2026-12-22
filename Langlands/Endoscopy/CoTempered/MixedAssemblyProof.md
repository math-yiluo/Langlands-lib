# Proof of the assembly of the mixed operators on `GL_N(E)`

The module `Langlands.Endoscopy.CoTempered.MixedAssemblyProof` proves
`MixedOperatorsAssemblyStatement` (module `MixedAssembly`) as the theorem
`mixedOperatorsAssembly`: `MixedSignedStatement`, `MixedNormalizedStatement`,
`MixedNormalizedSingleStatement`, `ArthurRowStatement` and `ShapeParityStatement` imply
`MixedOperatorsGLStatement`. The argument follows the proof of AGIKMS Proposition 4.5.2
(inductive step) and Corollary 4.5.3, where the operator of the comparison lives on the
extension of `π_ψ̂` by `π_{ψ̂'} × π_{ψ₀ᴬ}` with middle term `π_{ψ̂'} × Î_{ψ₀}`.

## Auxiliary lemmas

Write `D` for the conjugation data of `lift`: `ConjugationData.untwisted` when
`lift = none`, `q.aData` when `lift = some q`.

- `MixedOperators.swap_parity`: if `A` has parity `η` for `D`, so has `swapRep A`. For
  `q.aData` this is `QuadraticWeilLift.swap_hasParity`. For the untwisted data the same
  invariant form works: `(swapRep A) ((w, b), a) = A ((w, a), b)`, the conjugation is the
  identity, and `D.d = 1` is fixed by the swap.
- `MixedOperators.diagonalA_parity`: the same for `diagonalA A`, with
  `(diagonalA A) ((w, b), r) = A ((w, r), r)`; for `q.aData` it is
  `QuadraticWeilLift.diagonalA_hasParity`.
- `MixedOperators.Shape.degree_eq`: a block `A` of degree `N` of shape `φ₀ ⊠ S₂` has
  `N = e + e`, `e` the degree of `φ₀`. The trace identity of `Shape` at the identity reads
  `N = e · 2`, since the identity acts by the identity matrix in each of `A`, `φ₀` and the
  standard representation `Index.planeRep _ true` of degree `2`.

## The theorem

Fix the data of `MixedOperatorsGLStatement`: the family `X` over `Fin n` with the mixed
block `X k`, its shape `hX`, the parity `ε`, the rows `src` and `tgt`, and the terminal sign
`β` with its hypothesis `hβ`.

1. *Rows.* `ArthurRowStatement` gives the row `sub` of
   `Function.update (fun j => swapRep (X j)) k (diagonalA (X k))`: its member at `k` has parity
   `ε` by `diagonalA_parity`, the others by `swap_parity`, and its total degree is that of
   `X`, positive since `k` exists and all degrees are positive. It gives the row `base` of
   `fun _ : Fin 1 => swapRep hX.base` with the parity `-ε` of `ShapeParityStatement`, of
   positive degree `hX.e`.
2. *Arity.* Since `k : Fin n`, `n = m + 1`. Split on `m`.
3. *One block* (`n = 1`). Then `∑ j, d j = d k` (`k = 0`), and `Shape.degree_eq` gives
   `h₀ : e + e = ∑ j, d j`. `MixedSignedSingleStatement` (the first component of
   `MixedSignedStatement`) applied to `tgt`, `sub`, `base`, `h₀`, `src`, `β`, `hβ` gives an
   extension `ext` of `tgt.rep` by `sub.rep` with middle term the normalized induction of
   `base|det|^{-1/2} ⊠ base|det|^{1/2}`, and its signed half `s`.
   `MixedNormalizedSingleStatement` applied to the same data and `ext` gives the normalized
   half `nn`.
4. *Several blocks* (`n = m + 2`). `ArthurRowStatement` further gives the rows `hat` of
   `fun j => swapRep (X (k.succAbove j))` and `low` of `fun _ : Fin 1 => diagonalA (X k)`.
   The degree identities are `h₁, h₂` (positivity), `h` (by `Fin.sum_univ_succAbove`) and
   `h₀ : e + e = d k` (by `Shape.degree_eq`). `MixedSignedFamilyStatement` (the second
   component) gives `j₀`, `ι`, `ext`, the factorization `hj` of `ext.j` through `pairMap` and
   the signed half `s`; `MixedNormalizedStatement` applied to `j₀`, `ι`, `ext`, `hj` gives the
   normalized half `nn`.
5. *Assembly.* In both cases the operators are
   `MixedSign.Operators` with `σ`, `sub := sub.rep`, the middle term of `ext`,
   `quot := tgt.rep`, `seq := ext`, `compare := MixedOperators.assemble s nn`, and
   `regular` from `MixedSign.normalizer_eventually_ne_zero`. The twist is `σ` by
   construction, the identity of `tgt.rep` is the required isomorphism, and the quotient
   operator of `assemble s nn` is Arthur's action `tgt.action` by definition.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
