# Normalized double cosets and compression

For a compact open subgroup `K` of a topological group, `normalizedDoubleCoset K g`
is the complex double coset indicator divided by the number of left cosets in
`K g K`. Its action on `K`-fixed vectors is translation by `g` followed by the
normalized average over `K`.

If each `k ∈ K` factors as `u l`, with `g u g⁻¹` and `h⁻¹ l h` in `K`, the product
of the normalized indicators for `g` and `h` is the indicator for `g h` with the
same normalization. The proof applies `compressionMap_mul_of_factor` to the
identity coset vector in the permutation representation on `G/K`. For an
Iwahori contraction by `g`, inverting the Iwahori factorization puts the upper
factor first. The upper factor is contracted by powers of `g`, and conjugation
by `g⁻¹` carries the Levi and lower factors back into `K`. Induction gives
`normalizedDoubleCoset K g ^ m = normalizedDoubleCoset K (g ^ m)` for `m > 0`.

The contracting double coset calculation is the one used in W. Casselman,
*Introduction to the theory of admissible representations of p-adic reductive
groups*, draft of 1 May 1995, Lemma 4.1.5, p. 39
(`casselman-1995-admissible-representations`). Here the multiplication is
for mass-one indicators in the [coset model](../../Shimura/LevelHeckeAlgebra.md).
