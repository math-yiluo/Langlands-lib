# The determinant in Hodge coordinates

`HarrisHodgeCentralTrace` identifies the regular Hodge module with the entries of the selected columns of the embedding matrices. `hodgeColumnsEquiv` groups all rows in a column into one vector. Left multiplication on the module then applies the corresponding matrix independently to each vector.

`det_hodgeAction` conjugates the action by this equivalence and applies the determinant formula for a product of vector spaces. At each embedding the number of copies of the matrix is `realHodgeFunction`, by `card_kottwitzEmbeddingSupport`. Consequently `eval_hodge_columns` computes the Hodge determinant polynomial at arbitrary complex coefficients as the product of the determinants of the corresponding matrix sums raised to these multiplicities.
