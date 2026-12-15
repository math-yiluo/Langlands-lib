# The matrix criterion for parity

`Langlands.Endoscopy.Parameter.parityMatrix` proves
[`ParityMatrixStatement`](ParityComparisonStatement.md) for every group, conjugation datum
$(c,d)$, dimension $N$, representation $\rho$ and scalar $\varepsilon$ in the statement.
Both predicates require $\varepsilon\in\{1,-1\}$. The proof carries this condition unchanged in each direction.

For a complex $N\times N$ matrix $A$, write $B_A(x,y)=x^tAy$ on column vectors.
Mathlib's `Matrix.toBilin'` is the linear equivalence $A\mapsto B_A$.
By its injectivity and extensionality in each argument, $A=C$ exactly when
$B_A(x,y)=B_C(x,y)$ for all $x,y$ (`gram_eq_iff`).

Apply this observation to two identities.

* `gram_invariant_iff` uses `Matrix.toBilin'_comp` to identify
  $B_{P^tAQ}(x,y)$ with $B_A(Px,Qy)$. Hence $P^tAQ=A$ expresses precisely
  invariance under $P=\rho(c(g))$ on the first argument and $Q=\rho(g)$ on the second.
* `gram_parity_iff` evaluates the proposed matrix equation on the ordered pair $(y,x)$.
  With $R=\rho(d)$, the ordinary transpose identity for the dot product and associativity of matrix action give
  $$B_{A^t}(y,x)=B_A(x,y),\qquad B_{\varepsilon AR}(y,x)=\varepsilon B_A(y,Rx).$$
  Interchanging the two universal quantifiers therefore identifies $A^t=\varepsilon AR$
  with the required symmetry. For a lift $w$, the factor on the right is $R=\rho(w^2)$.

Given a nondegenerate pairing, surjectivity supplies its Gram matrix $A$.
By `nondegenerate_toBilin'_iff_det_ne_zero`, its determinant is nonzero, so
`GeneralLinearGroup.mkOfDetNeZero` gives an invertible witness for both matrix identities.
Conversely an invertible witness has nonzero determinant, hence gives a nondegenerate $B_A$.
The same two identities recover invariance and symmetry for that form.

This is the coordinate comparison in C. P. Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, `mok-1206-0882-v5`, §2.2, pp. 11–12, (2.2.3)–(2.2.6),
PDF SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
The calculation only uses the indicated matrices, so it applies without an admissibility hypothesis.
