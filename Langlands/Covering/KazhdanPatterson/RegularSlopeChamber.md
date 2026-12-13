# Translation in a regular slope chamber

`Jacquet.IsRegularSlopeChamber B φ y s d` records a diagonalization over the field map `φ` of the embedded Levi element `y` by the embedded Levi element `s`. The diagonal entries `d` are distinct, have constant multiplicative valuation within each block and have strictly increasing valuations across blocks. Regular semisimplicity follows from `isRegularSemisimple_iff_injective_of_conj`.

`translatedDiagonal` scales each diagonal entry by the image of its block scalar. The `translate` lemma retains the diagonalizer whenever the translated entries still have strictly ordered valuations across blocks. Apply `conj_block_eq_diagonalUnits` and `conj_scalar_mul_eq` in each block, and assemble them using `leviEmbedding_diagonalUnits`. Equal translated entries must be in the same block by strict separation, where cancellation of the common scalar gives equality of the original entries.

`translate_of_monotone` supplies the separation condition for any tuple of scalars with nondecreasing multiplicative valuations, assuming the field map preserves and reflects the valuative relation. This follows by multiplication of the weak inequality for scalar valuations with the strict inequality for the original entries.
