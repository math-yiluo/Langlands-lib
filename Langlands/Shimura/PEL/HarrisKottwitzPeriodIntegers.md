# Detecting period integers in the Witt ring

Let $J$ be the field of a `FrobeniusExtension` and $O$ its ring `virtualIntegers` defined using the geometric embedding. For a perfect field $k$ of characteristic $p$, write $W=W(k)$ and $L=\operatorname{Frac}(W)$. The theorem `periodInteger_iff` proves that every embedding $i:J\to L$ compatible with the specified $\mathbf Q_p$-scalars satisfies $i^{-1}(W)=O$. This is the scalar intersection criterion used in descent of the integral dual lattice.

`FrobeniusExtension.mem_integers_iff` identifies $O$ with the valuation integers of the local field. For the forward inclusion, `PadicField.TopologicalData.isIntegral_iff_mem_integers` gives an integral dependence equation over the valuation integers of $\mathbf Q_p$. The homomorphism `baseInteger` views these coefficients as $p$-adic integers, so we can transport the equation to $W$. Integral closedness gives $i(a)\in W$.

For the converse, if $a\notin O$ then its geometric norm exceeds one. For large $n$ we have $p^{-1}/a^n\in O$. If $i(a)$ were in $W$, multiplication by $i(a)^n$ would put $p^{-1}$ in $W$, contradicting `WittVector.irreducible`.
