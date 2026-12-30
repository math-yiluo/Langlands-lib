# Removing proper products and isolating one simple datum

`LateSimpleIsolationStatement` separates two steps of the twisted linear comparison at a **single matched test**. Arthur, *The Endoscopic Classification of Representations*, §5.1, (5.1.8) and Corollary 5.1.3 (i)–(ii), is the source of the argument. In §7.3, proof of Lemma 7.3.2, this is the reduction to the even degree, trivial determinant case. The statement abstracts the cancellation under explicit inputs, including the earlier twisted linear evaluation. It does not remove the source's restrictions on obtaining that evaluation, in particular the exclusion of ε-parameters in the argument for (5.1.8).

Fix an elliptic parameter $ψ$, separation and injectivity for its ambient parameter model, the lower ranks `R.Below N`, the specialized Hecke comparison, and a test $f$ with matching tests $y_e$ at all data. Write $V_e$ for the actual stable contribution on $y_e$ at class $c(ψ)$ and radius $t(ψ)$. Fix a simple datum $i$.

* `Late.ProperValue` specifies a class product for the composite embedding, symmetry of the test and a lift factorization `ProductFibre.LiftFibres`, including the lower stable inductions. This also makes sense for the ordinary comparison with a further transfer $q$.
* `Late.TwistedEvaluation` requires an independent evaluation of the twisted GL form $P.\mathrm{form}(\mathrm{id},C,ψ)(f)$ by a summable family $\iota_e p_e$ of predicted terms. The predictions are zero at simple data other than $i$. At each nonsimple datum the test and prediction are both zero, or `ProperValue` is given and the prediction is the sum over its lifts, weighted by inverse orders and signs. The evaluation and this identification of predictions are hypotheses. In particular the prediction at $i$ must be identified separately with the intended main term in an application.

The first conclusion is
$$
\sum_{d\,\mathrm{simple}} \iota_d V_d = \iota_i p_i
$$
in the `HasSum` sense. If the family has `Determinants`, $ψ$ has the determinant of $i$ and that character is nontrivial or $N$ is odd, the second conclusion gives `Late.IsolatedSimple` for $V_i$ and $p_i$. This criterion makes no assertion of uniqueness for even $N$ with trivial determinant or from the pair of unitary embeddings. It does not give a lift of arbitrary ordinary tests to twisted GL.
