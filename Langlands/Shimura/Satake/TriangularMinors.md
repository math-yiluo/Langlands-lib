# Principal minors of a triangular product

Module `Langlands.Shimura.Satake.TriangularMinors`, namespace `Langlands.Shimura.SatakeAlgebra`.
The file contains linear algebra over a valued field only.

## Setting

`F` is a field with a valuation `v : Valuation F ℤᵐ⁰`. Values are written `exp(-z)` with
`WithZero.exp`, so a larger exponent `z` means a smaller value. `A` and `B` are integral
`n × n` matrices (all entries of valuation `≤ 1`). `d` is a diagonal with `v(d_i) = exp(-μ_i)`
for a decreasing `μ`.

## Declarations

- `suffixSum f j` is the sum of `f` over the last `j` positions `n - j ≤ i`. `lastEmb j` is the
  embedding of `Fin j` onto these positions (`map_lastEmb`, `sum_lastEmb`).
  `suffixSum_self`: for `j = n` it is the total sum.
- `suffixSum_le_sum_emb`: for decreasing `μ`, the sum of `j` values of `μ` at distinct positions
  is at least the sum of its last `j` values. Proof: compare the chosen set `S` with the last
  positions `T`. Every element of `S \ T` lies before every element of `T \ S`, and the two
  differences have the same size.
- `exp_sum`: `exp(∑ f) = ∏ exp(f)`. `val_det_le_one`: the determinant of an integral matrix is
  integral, through the determinant over the valuation ring.
- `sum_emb_ge_of_triangular` treats an upper triangular product `X = A · diag(d) · B` with
  `v(X_{ii}) = exp(-λ_i)`. Any lower bound `b` for sums of `j` distinct entries of `μ` also bounds
  `∑_a λ_{e(a)}` from below for every order embedding `e : Fin j ↪o Fin n`.
- `sum_eq_of_triangular`: if `A` and `B` also have integral inverses, then
  `∑ μ_i = ∑ λ_i`.

## Proofs

For `sum_emb_ge_of_triangular`, the principal submatrix of `X` indexed by `e` is upper
triangular. Its determinant is the product of the diagonal entries at `e(a)`, of valuation
`exp(-∑_a λ_{e(a)})`. The submatrix is the product of the `j × n` matrix
`A[e rows] · diag(d)` and the `n × j` matrix `B[e columns]`. The Library's Cauchy–Binet
expansion over embeddings (`GeneralLinear.Spherical.det_rectangular_mul_eq_sum_embeddings`)
writes its determinant as a sum over embeddings `f : Fin j ↪ Fin n` of
`∏_a A_{e(a), f(a)} d_{f(a)}` times an integral minor of `B`. Each term has valuation
`≤ exp(-∑_a μ_{f(a)}) ≤ exp(-b)`. The ultrametric inequality gives the same bound on the
determinant.

For `sum_eq_of_triangular`, the determinants of `A` and `B` have valuation `1`, being integral
with integral inverses. So the valuation of `det X = ∏ X_{ii}` equals that of `∏ d_i`.

## Use

At each place above `p`, a point `k λ(p) k'` of the double coset of a dominant `λ`, with `k, k'`
in the level, equals `b k''` with `b` upper triangular. The two results then say that the
Iwasawa valuation `ν` of the coset is bounded by `λ` in the dominance order. This is the
triangularity used in Cartier, *Representations of p-adic groups: a survey*, Corvallis I (1979),
§4.2 (printed p. 148), source `cartier-1979-representations-padic-groups`. Here it is proved with
minors.
