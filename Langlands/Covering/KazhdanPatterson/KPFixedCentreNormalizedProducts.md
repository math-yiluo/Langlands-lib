# Normalizing a selected sum of trace products

For a finite set $Y$, write $P(\pi,f)$ for the product of the traces of the
local tests $f_v$ on the representations $\pi_v$. Given a selection predicate
$A$ and complex coefficients $d_i$, `HasKPWeightedTraceProduct` means

$$\sum_i \mathbf{1}_{A(i)} P(\pi_i,f)d_i=P(\rho,f)$$

in the sense of `HasSum`. Its `of_scaled` lemma divides the weights by a
nonzero common scalar on the right. Its `exists_nonzero` lemma detects one
selected index with nonzero weight and nonzero trace at every place of $Y$
when all the target traces are nonzero. Otherwise the zero family would
sum to a nonzero product. No positivity assumption on the weights is needed.

The matching condition at infinity passes unchanged from the initial factors to the resulting tensors. `exists_normalizedProductsOfKind` accepts `.orbital` for identities of orbital integrals and `.pointwise` for identities on conjugates. `exists_normalizedProducts` is the pointwise specialization.

`KPTraceCoverData.exists_normalizedProductsOfKind` applies this identity to the
sector summands lifting outside $Y$. It uses the hypotheses of
`exists_weightedTensorOfKind`, including spherical orbital transfer, tame targets
and paired units outside $Y$, matching factors at infinity, and a fixed
sector expansion and local models. In addition `HasKPSourceDetection` is
assumed for the ordinary averaged units and infinite factors. The conclusion
provides a single weight family for all regular power tests on $Y$ with an
elliptic place. For each tuple the comparison holds for the constructed
matching pair conditional on `HasProductCuts` with the prescribed measures.

The proof obtains $z\ne 0$ from `HasKPSourceDetection.exists_factor`.
Write $a,b$ for the products over $Y$ of the two families of local trace
multipliers. The matching pair from `exists_weightedTensorOfKind` supplies a
sum equal to the compressed ordinary trace divided by $b$. Evaluating that
same compression by the detecting factorization and `RealizesPowerTraces`
gives $P(\rho,f)az$. Dividing the weights by $az/b$ therefore works even
when $P(\rho,f)=0$. The individual normalized weights need not equal one.
