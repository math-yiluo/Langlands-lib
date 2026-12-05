# Changing the generator in a cyclic field globalization

`Langlands.TraceFormula.IsCyclicShiftSplit.of_coprime_pow` starts with a split
tensor algebra with coordinates indexed by `Fin l` in which `σ` acts by the
one-step shift. Iteration gives translation by `r` for `σ ^ r`. If `r` is
coprime to the positive degree `l`, multiplication by `r` is a permutation
of `ℤ/lℤ`. Using this permutation to reindex the coordinates carries translation
by `r` to the one-step shift in the new coordinates.

`Langlands.BaseChange.exists_generatorChange_at_uniquePlace` starts with a
cyclic local field extension, a cyclic number-field extension of the same
degree, and the equivariance of a completion comparison for the first
generator. The local Galois group has order `l`, so the second generator
is a power of the first. Its order forces the exponent to be coprime to `l`.
The same power of the global generator gives a cyclic algebra structure on
the same extension. Equivariance of the completion comparison for this power
follows by iteration, using the multiplicative comparison of global and
completion automorphisms.

These are algebraic consequences of the split coordinates and distinguished
completion used in the number-field globalization of Arthur–Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter I, §6.3, printed pp. 54–55. They allow the same globalization
to be used with either generator in the comparison of local lifts in the
proof of Theorem 6.2(c), printed p. 57. The source is
`arthur-clozel-1989-base-change`, with SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
