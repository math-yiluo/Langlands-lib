# The generic fibre of the completed coefficient algebra

For a finite place \(p\) of a number field \(K\), write \(R\) for the
valuation ring in \(K_p\). If \(L/K\) is a number field extension, the
completed coefficient algebra is \(S=R\otimes_{\mathcal O_K}\mathcal O_L\).
The equivalence `IntegralTensor.genericFiberEquiv` exchanges the factors in
\(S\otimes_R K_p\), cancels the intermediate base change along
\(\mathcal O_K\to R\), and applies `IntegralModelFieldTensor.tensorEquiv`.
The result is the product of the fields \(L_q\) over the places \(q\) above
\(p\).

On the image of \(S\), `genericFiberEquiv_includeLeft` compares this map to
`IntegralTensor.tensorEquiv` by checking pure tensors and using additivity.
The surjectivity of the integral equivalence then shows that the image
consists exactly of the tuples whose entries belong to the respective
valuation rings. This is `mem_range_includeLeft_iff`.
