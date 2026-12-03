# Backward bounds for unitary translation recurrences

`UniformWeakProjectionWindowBoundStatement` concerns a family \(F_\omega\) of
complex functions on a group and a right translation \(a\) coming from the
component homomorphism. Suppose the weak and positive parts of the family have
uniform split annihilators in the sense of `HasUniformSplitAnnihilators`.
Then there are a window length \(L>0\), a degree \(d\), and a constant \(C>0\).
If \(\lvert F_\omega(x a^{n+k})\rvert\le B\) for \(0\le k<L\), the weak part
at \(x\) has norm at most \(C(1+n)^d B\).
`uniformWeakProjectionWindowBound` proves the statement.

`norm_le_of_unitary_translation_annihilator` bounds the value of a function
using a later finite window of its right translates. The polynomial
annihilating the right translates has all roots of norm one.

The inverse translation obeys the corresponding recurrence with reciprocal
roots. The proof uses the identity
\(T^{-1}-c^{-1}=-c^{-1}T^{-1}(T-c)\) for each factor of the polynomial.
The reciprocal roots have norm one, so
`Langlands.Analysis.norm_le_of_aeval_seqShift_eq_zero` applies to the sequence
of inverse translates from the end of the window. Its polynomial estimate
at the original point gives the claimed bound.

For the weak projection, `exists_norm_le_sum_translates` first bounds weak
values in a forward window by full values in a window enlarged by the degree
of the projection polynomial. The constants are uniform by the spectral gap
between the unitary and positive roots and the fixed annihilator degrees.
Applying the inverse-translation estimate to the weak values gives the
polynomial cost in the offset \(n\).

The calculation extends the role of the translation polynomial in
Waldspurger's proof of Lemma VI.2.3. Norm one of the roots of the weak part
permits transport of a bound toward the original Levi point. [Waldspurger,
printed pp. 299–301](https://doi.org/10.1017/S1474748003000082).
