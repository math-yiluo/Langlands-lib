# Local word bounds for polynomial kernels of a Lie group sum of squares

The declarations are in `Langlands.Geometry.Manifold.SquareSumWordBound`, module
`Langlands.Geometry.Manifold.SquareSumWordBound`.

## Setting

`G` is a Lie group modelled on a finite-dimensional real normed space `E`, with Lie algebra
`𝔤 = GroupLieAlgebra 𝓘(ℝ, E) G`. `X : Fin m → 𝔤` is a family of directions,
`D : 𝔤 →ₗ[ℝ] Module.End ℂ V` a real-linear map into the complex-linear operators on a complex
vector space `V`, and `e : V →ₗ[ℂ] (G → ℂ)` realizes `V` by functions. The compatibility
hypothesis `hD` says that `D Y` is the right derivative along `Y`:
`groupDirectionalValue 𝓘(ℝ, E) Y (e v) x = e (D Y v) x`.

## Declarations

- `wordOperators X D`: the algebra homomorphism from word combinations
  `MonoidAlgebra ℂ (FreeMonoid (Fin m))` to `Module.End ℂ V` sending the letter `i` to `D (X i)`.
- `wordOperators_pullback`: under `hD`, the word action `lieWordAction X P` (iterated
  `groupDirectionalValue` along the letters) of `e v` is `e (wordOperators X D P v)`.
- `squareWords`: the word combination `∑ i, [i, i]`, with `wordOperators_squareWords`
  (its image is `∑ i, D (X i) ^ 2`), `squareWords_homogeneous` (all its words have length 2)
  and `squareWords_symbol_pow_ne_zero` (if the `X i` span `𝔤`, the symbol of `squareWords ^ k`
  at a nonzero real covector `ξ` is `(∑ i, ξ (X i)²)^k ≠ 0`).
- `exists_wordOperators_eq_prod`: if the `X i` span `𝔤`, every product
  `D Y₁ * ⋯ * D Yₖ` (`(Ys.map D).prod`) is `wordOperators X D Q` for some word combination `Q`.
- `exists_local_wordBound` (main result): assume `hD`, that the `X i` span `𝔤`, and that every
  `e v` is smooth. For a monic polynomial `p` and a list `Ys` of directions there are a compact
  set `K ⊆ G` and `C ≥ 0` such that for every `v` with `p(∑ i, D (X i)²) v = 0`, every `x ∈ G`
  and every real `M` with `‖e v (x g)‖ ≤ M` for all `g ∈ K`,

  ```
  ‖e ((Ys.map D).prod v) x‖ ≤ C * M.
  ```

## Proof

Write `p(∑ D(X i)²)` as the image of `Ptop + Plow`, with `Ptop = squareWords ^ deg p`
homogeneous of length `2 deg p` and `Plow = ∑_{j < deg p} p_j squareWords ^ j` of shorter words
(`IsHomogeneous.pow`, `isLower_sum`). The symbol of `Ptop` vanishes at no nonzero covector, so the
interior estimate `lieGroupEllipticInteriorEstimate` applies to `Ptop`, `Plow` and the word
combination `Q` of `exists_wordOperators_eq_prod`; it yields `K` and `C`. For `v` as in the
statement and `x ∈ G`, the left translate `ψ(g) = e v (x g)` is smooth and, since left-invariant
word operators commute with left translation (`lieWordAction_leftTranslation`) and
`wordOperators_pullback`, satisfies `(Ptop + Plow) ψ = 0`. The estimate gives
`‖(Q ψ)(1)‖ ≤ C M`, and `(Q ψ)(1) = e (wordOperators X D Q v) x = e ((Ys.map D).prod v) x`.

## Origin

The result is internal to the Library. It extends
`Langlands.Geometry.Manifold.exists_directional_bound_of_squareSum_polynomial`
(module `Langlands.Geometry.Manifold.SquareSumInteriorBound`), which bounds first derivatives of
globally bounded solutions, to arbitrary iterated derivatives with a bound by the supremum on a
translate of a fixed compact set; this local form gives moderate-growth estimates for all
derivatives with the exponent of the function itself. The definitions `wordOperators`,
`squareWords` and their first three properties repeat private auxiliary declarations of that
module, with the same proofs. The analytic input is the interior estimate for elliptic
left-invariant operators, `lieGroupEllipticInteriorEstimate`.
