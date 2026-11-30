# The standard polynomial and prime rings satisfying a standard identity

The module `Langlands.Algebra.StandardPolynomial` defines the standard polynomial and proves the
ring-theoretic facts about it used in `Langlands.Analysis.OperatorAlgebraFiniteOrbit`.

## Definition

For a ring `R` and `x : Fin n → R`,

```
standardPolynomial x = ∑_{σ ∈ Perm (Fin n)} sign(σ) • x (σ 0) * x (σ 1) * ⋯ * x (σ (n-1))
```

(`Langlands.Algebra.standardPolynomial`; the product is `(List.ofFn fun i => x (σ i)).prod`).
This is the standard polynomial `s_n` of the theory of polynomial identities. A ring *satisfies
the standard identity `s_n`* if `s_n` vanishes on all `n`-tuples of its elements.

## Results

- `map_standardPolynomial`: a ring homomorphism `f` satisfies
  `f (s_n(x)) = s_n(f ∘ x)`.
- `standardPolynomial_eq_alternatization`: for an algebra `B` over a field `k`, `s_n` is the
  alternatization of the multilinear map `(x_0, …, x_{n-1}) ↦ x_0 ⋯ x_{n-1}`
  (`MultilinearMap.mkPiAlgebraFin`).
- `standardPolynomial_eq_zero_of_finrank_lt`: if `B` is finite-dimensional over `k` with
  `finrank k B < n`, then `s_n` vanishes on `B`. An alternating multilinear map vanishes on
  linearly dependent families, and `n` vectors in a space of dimension `< n` are dependent.
- `standardPolynomial_mem_of_rank_le`: let `𝔪` be a left ideal of `B` (Mathlib's
  `Ideal B`) with `Module.rank k (B ⧸ 𝔪) ≤ N`, and let `N * N < n`. Then every value of `s_n`
  on `B` lies in `𝔪`. Proof: left multiplication gives an algebra map
  `B → Module.End k (B ⧸ 𝔪)` into an algebra of dimension `≤ N² < n`, so it kills `s_n(x)` by
  the previous result and `map_standardPolynomial`. Applying the image of `s_n(x)` to the class
  of `1` gives `s_n(x) ∈ 𝔪`.
- `false_of_staircase` (**staircase lemma**): let `A` be a subring of `R` that is prime in the
  sense `a ≠ 0, b ≠ 0 → ∃ m ∈ A, a * m * b ≠ 0` (for `a, b ∈ A`) and satisfies `s_{2k+1}`. Then
  there are no elements `F 0, …, F k` of `A` that are nonzero, mutually orthogonal
  (`F i * F j = 0` for `i ≠ j`) and satisfy `x * F i * F i = 0 → x * F i = 0` for all `x : R`.

## Proof of the staircase lemma

`exists_staircase` builds, by induction on `j ≤ k`, a sequence `y 0, …, y (2j)` of elements of
`A` with nonzero product `y 0 ⋯ y (2j)`, last term `y (2j) = F j`, and such that each `y l` is
a left multiple of `F ((l+1)/2)` and a right multiple of `F (l/2)`. The start is `y 0 = F 0`.
For the step, let `P = y 0 ⋯ y (2j)`. The hypothesis on squares gives `P * F j ≠ 0` and
`F (j+1) * F (j+1) ≠ 0`. By primeness there is `m ∈ A` with
`P * F j * m * F (j+1) * F (j+1) ≠ 0`. Append `y (2j+1) = F j * m * F (j+1)` and
`y (2j+2) = F (j+1)`.

For `j = k` the identity permutation contributes the nonzero product `y 0 ⋯ y (2k)` to
`s_{2k+1}(y)`. Every other permutation `σ` has a descent: an index `i` with
`σ (i+1) < σ i` (`exists_descent`). Put `a = σ i` and `b = σ (i+1)`, so `b < a`. Then
`y a * y b` is `(u * F ((a+1)/2)) * (F (b/2) * v)`. Since `b < a`, the indices `(a+1)/2` and
`b/2` are different, so this product is zero by orthogonality. A product with two adjacent
factors whose product is zero vanishes (`list_prod_eq_zero_of_adjacent`). Hence
`s_{2k+1}(y)` equals the nonzero identity term, contradicting the identity `s_{2k+1} = 0` on
`A`.

## Provenance

The standard polynomial and the bound "`s_n` vanishes on an algebra of dimension `< n`" are
classical in the theory of rings with polynomial identities. The staircase lemma is internal to
the Library. It is an elementary substitute, for the case needed, for Kaplansky's theorem that
a primitive ring satisfying a polynomial identity is finite-dimensional over its centre.
