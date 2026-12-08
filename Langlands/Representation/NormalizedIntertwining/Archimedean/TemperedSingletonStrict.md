# Strict-chamber regularity and nonvanishing for tempered singleton blocks

`TemperedSingletonStrictUnnormalizedNonvanishing F S` states that for a family of
irreducible admissible tempered blocks of size one, a permutation \(\sigma\), and the
self-dual measure of `a : Fˣ` in the parameter system `S`, there exists an unnormalized
presentation which is regular and has nonzero value at every parameter satisfying
\(\operatorname{Re}(s_i-s_j)>0\) on the inversions of \(\sigma\). The field `F` carries
`RCLike` and `MeasurableSpace` structures. The module proves the proposition for the real
and complex parameter systems.

The character classification in `AdjacentSimplePresentation` realizes each singleton
block by its determinant character. The membership lemmas in `RealSingletonNormalizedSwap`
and `ComplexSingletonNormalizedSwap` give singleton Langlands parameters from these
characters. By the parameter comparison in `TemperedParameters`, the real parts of their
exponents are zero. The strict-cone regularity and nonvanishing lemmas in
`RealSingletonNonvanishing` and `ComplexSingletonNonvanishing` then apply to the
unshifted inversion differences of \(s\).

For `complex_discreteStrictUnnormalizedNonvanishing`, each block is irreducible
admissible and satisfies `IsDiscreteSeriesBlock` for some real parameter. This
supplies a singleton parameter of a unitary character. Its length forces the block
size to be one and its exponent shows temperedness. Thus the original block shape
is the singleton shape and the complex result applies.
