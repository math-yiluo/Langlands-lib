# Separation by leading Satake characters

`SatakeParameter K r` pairs a tuple of eigenvalues with a Satake character for that tuple in rank `r + 1`. The linear map `satakeEvaluation K r` sends a Hecke function to its values on these characters.

The general linear Satake characters separate the elements of each spherical Hecke algebra. Evaluation at these characters therefore embeds each algebra linearly into a space of scalar functions. The finite tensor product of these embeddings is again injective as a map to scalar functions on the product of the parameter spaces, by `functionTensorEvaluation_injective`.

The hypothesis of `eq_sum_product_of_satake` gives equality of the evaluation functions of two weighted sums of pure tensors. Injectivity gives equality of the tensors. Applying the tensor lift of a product of linear functionals then gives the same weighted identity for those functionals. This permits point evaluation on the leading factors while the scalar coefficients record the remaining factor.
