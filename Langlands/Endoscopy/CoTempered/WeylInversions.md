# Inversion products for a stabilizer of the Levi parameter

`WeylInversionsStatement` isolates the change of indexing in the
normalizing constants for a fixed Levi. The source is the comparison in
AGIKMS v3, Appendix A.6, pp. 151–155, in the stabilizer setting used in
§6.2, p. 104. See also Arthur, *The Endoscopic Classification of
Representations*, §2.3, pp. 90–95 and Mok, arXiv:1206.0882v5, §3.3,
pp. 61–67 for the normalization and lift product.

Write $S$ for a positive set of labels. `reverses S u` is the set of
$\beta\in S$ with $-u\beta\in S$. For the signed element $a$, use
`move a`, the action by precomposition with the inverse on the dual
weights, and `a.act` on the reduced root labels. Let
\[
 k(a) = \left(\prod_{z\in I_{\rm red}(a)}\lambda_z\right)^{-1}
         \prod_{\beta\in I_{\rm dual}(a)}\epsilon_\beta .
\]
This is `multiplier L ε lam a`. In the application the factors are the
rank-one field constants and the epsilon factors at $1/2$ on the weight
spaces of the Levi parameter, respectively. `Stable` is equality of
individual factors under transport by $a$ on the union of each positive
set and its negative.

Assume `ClassicalWeight.Realizes` and `ClassicalFold.Realizes` for the
path $a,b$ from the Levi to itself at both steps, and `Stable` for $a$.
For the factor functions of `LiftScalar.Factors B`, the conclusion is
$k(1)=1$, `B.first` $= k(a)$, `B.second` $=k(b)$ and `B.direct`
$=k(ba)$. The second equality of path products is substantive since
`B.second` uses the first source coordinates. The assertion works for
both components of type D. It concerns reindexing only and makes no
comparison of the product $k(a)k(b)$ with $k(ba)$.
