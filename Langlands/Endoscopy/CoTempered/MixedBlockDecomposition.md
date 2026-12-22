# Simultaneous block coordinates in the Artin convention

`BlockDecomposition` gives one basis change and an indexing of the coordinates
in which a common-closure L-parameter becomes a block diagonal family of the
`ArtinBlock.rep` parameters. `exists_decomposition` applies to every positive
rank. This gives the character calculation for the ordinary labels of the GL
rows used with AGIKMS, Corollary 4.5.3 and §7.6.

First take the geometric Weil–Deligne class computed by `artinWD`. Apply
`ParameterNormalForm.exists_blocks` to a representative, with the continuity
criterion for local Weil representations. Subtracting one from each positive
length gives the symmetric power degrees. The rank of the sum supplies an
indexing of the matrix coordinates.

Form the block diagonal L-representation over the standalone field.
`TraceSum.diagonalEquiv` identifies its geometric pair with the direct sum of
the geometric pairs. Duality commutes with this sum, so `ArtinBlock.parameter`
identifies the Artin class of the diagonal representation with the original
class. The forgetful map is injective, parameter duality is involutive and
`localWDClass_injective` recovers conjugacy. Surjectivity of the change of Weil
group then gives the same conjugacy on the common closure. The theorem `trace`
follows by invariance under conjugacy and summing diagonal entries in the new
indexing.
