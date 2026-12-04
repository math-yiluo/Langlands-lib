# Matrices over a finite field of maximal multiplicative order

Let `k` be a finite field with `q` elements, `n` a finite index type with
`N = card n > 0`, and `A ∈ M_n(k)` a matrix whose multiplicative order is
`q^N - 1`. This module shows that `A` satisfies the residue conditions
`IsRigidResidue A (q - 1) (q^N - 1)` of
`Langlands.BaseChange.AuxiliaryResidueRigidity`, and that such matrices exist
for every `N > 0`. Henniart–Herb, *Automorphic induction for GL(n)*,
Appendix A.1 (printed p. 185), require of the element `ζ` of their auxiliary
construction only that its residue generate the residue field of the
unramified extension of degree `N` over the residue field of the base.
Choosing the residue of `ζ` of maximal multiplicative order `q^N - 1`, as is
done here, is a stronger condition, made to meet the hypotheses of the
rigidity argument in `Langlands.BaseChange.AuxiliaryResidueRigidity`.

## Statements

* `commute_of_mem_adjoin`: a matrix commuting with `A` commutes with every
  element of `k[A]` (`Algebra.adjoin k {A}`).
* `aeval_mem_span_pow`, `finrank_adjoin_le`: every polynomial in `A` is a
  combination of `1, A, …, A^{N-1}` (Cayley–Hamilton), so
  `dim_k k[A] ≤ N`.
* `isUnit_of_pow_eq_one_of_ne_zero`: `A^Q = 1` with `Q ≠ 0` makes `A` a unit.
* `card_subalgebra`: a subalgebra `S` of `M_n(k)` has `q^{dim S}` elements.
* `card_le_of_orderOf`: a subalgebra containing an element of order `L ≠ 0`
  has at least `L + 1` elements.
* `two_le_card`: `q ≥ 2`.
* For `A` of order `q^N - 1`:
  * `orderOf_ne_zero`;
  * `finrank_adjoin_eq_and_eq_pow`: `dim_k k[A] = N`, and every nonzero
    element of `k[A]` is a power of `A` (so `k[A]` is a field with `q^N`
    elements);
  * `mem_adjoin_pow`: `A ∈ k[A^{q-1}]`;
  * `isRigidResidue_of_orderOf`:
    `IsRigidResidue A (q - 1) (q^N - 1)`.
* `exists_matrix_orderOf k hN`: for `N > 0` there is
  `A ∈ M_N(k)` of multiplicative order `q^N - 1`.

## Proof

1. *Counting.* `k[A]` has at most `q^N` elements. The powers `A^i`,
   `0 ≤ i < q^N - 1`, are distinct units in `k[A]`, hence nonzero, so they
   are exactly the nonzero elements of `k[A]`, and `k[A]` has `q^N` elements,
   so `dim_k k[A] = N`.
2. *`k[A^{q-1}] = k[A]`.* The order `L` of `B = A^{q-1}` is
   `(q^N - 1)/(q - 1) ≥ q^{N-1}`, so `k[B]` has more than `q^{N-1}` elements,
   hence dimension at least `N`. As `k[B] ⊆ k[A]` and `dim k[A] = N`, they
   are equal. Thus a matrix commuting with `A^{q-1}` commutes with `A`.
3. *Commutant.* Fix a nonzero vector `v ∈ k^n`. The map `x ↦ x v` from
   `k[A]` to `k^n` is injective (nonzero elements of `k[A]` are units) and
   both sides have dimension `N`, so it is bijective. If `P` commutes with
   `A`, write `P v = x₀ v` with `x₀ ∈ k[A]`. For any `w = y v`, `y ∈ k[A]`,
   `P w = y P v = y x₀ v = x₀ w`, since `P` and `x₀` commute with `y`. So
   `P = x₀` is a polynomial in `A`.
4. *The remaining conditions.* Nonzero polynomials in `A` are powers of `A`,
   hence units; `A^{q^N - 1} = 1`; `q^N - 1 = -1 ≠ 0` in `k` since `q = 0` in
   `k`; and `w^{q-1} = 1` for `w ∈ kˣ`.
5. *Existence.* Let `L = FiniteField.Extension k p N` (an extension of degree
   `N`), let `α` generate the cyclic group `Lˣ`, of order `q^N - 1`, and let
   `A` be the matrix of multiplication by `α` in a `k`-basis of `L`. The map
   `Algebra.leftMulMatrix` is an injective algebra homomorphism, so `A` has
   the order of `α`.

The argument is internal; the counting in step 2 replaces the description of
subfields of finite fields.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, Appendix A.1,
printed p. 185, and the proof of Lemma 2 in A.5, printed p. 189. `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
