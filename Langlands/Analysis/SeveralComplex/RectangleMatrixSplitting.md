# Splitting off-diagonal matrix transitions

`analyticOnNhd_matrix_iff` compares matrix analyticity in the operator norm with
analyticity of every scalar entry. The proof uses the continuous linear maps
that extract entries and assemble them into a matrix.

`exists_block_matrix_split_near_rectangle_face` splits the product of the
upper block unipotent with off-diagonal block \(A\) and the lower block
unipotent with off-diagonal block \(-B\). The embeddings into the upper
and lower off-diagonal blocks are continuous linear maps between finite
dimensional spaces. Their values square to zero, so
`exists_unipotent_split_near_rectangle_face` supplies the two invertible
analytic factors.

In the generator gluing step of Cartan's argument, \(A\) and \(B\) express
each set of generators in terms of the other on the overlap.
[Cartan, exposé 19, §§2–3](https://numdam.org/item/SHC_1951-1952__4__A19_0/)
