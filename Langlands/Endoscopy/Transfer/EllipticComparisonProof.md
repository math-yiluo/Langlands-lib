# Proof of the elliptic comparison

`Langlands.Endoscopy.Transfer.Spherical.ellipticComparison` proves `EllipticComparisonStatement`, the [elliptic comparison](EllipticComparison.md). That statement isolates the linear argument of Lemaire–Mœglin–Waldspurger, [*Le lemme fondamental pour l'endoscopie tordue*, §4.12](https://arxiv.org/abs/1506.03383). The proof uses only the fields of `EllipticFamily` and the hypotheses on the generators. Write $X_i$ for `triplet i`, $Y_i$ for `usual i`, $\omega_i$ for `weight i`, and $L(v)$ for the left restriction `restrict P l (realize v)`.

## Distinct weights are orthogonal

`weight_orthogonal` takes a vector $v$ with $\mathrm{act}(g)\,v=\omega_i(g)\,v$ for every $g$, and an index $j\ne i$. By `coordinate`, $\langle X_j,\mathrm{act}(g)\,v\rangle=\omega_j(g)\langle X_j,v\rangle$. The inner product is linear in its second argument, so the left side is $\omega_i(g)\langle X_j,v\rangle$. If $\langle X_j,v\rangle\ne0$, cancelling it gives $\omega_i(g)=\omega_j(g)$ for every $g$. Then `distinct` gives $i=j$, a contradiction. By `equivariant` and `eigen`, the lemma applies to $v=Y_i$ and to $v=X_i$.

## The projection coefficient

`projection_scalar` proves the first part of the statement. The realization of the zero vector is zero, so `nonzero` gives $X_i\ne0$, and therefore $\langle X_i,X_i\rangle\ne0$. Put

$$c=\frac{\langle X_i,Y_i\rangle}{\langle X_i,X_i\rangle}.$$

Then $\langle X_i,Y_i-cX_i\rangle=0$ by the choice of $c$. For $j\ne i$, both $\langle X_j,Y_i\rangle$ and $\langle X_j,X_i\rangle$ vanish by `weight_orthogonal`. Conversely, any $c'$ that makes $Y_i-c'X_i$ orthogonal to $X_i$ satisfies $\langle X_i,Y_i\rangle=c'\langle X_i,X_i\rangle$, so $c'=c$.

## Unit evaluation and norm

`compare_line` proves the second part. The forward direction is substitution. For the converse, let $c$ be the projection coefficient. The vector $Y_i-cX_i$ is orthogonal to every $X_j$, so `off` shows that its left restriction vanishes. Since `realize` and `restrict` are linear, evaluation at $1$ gives

$$L(Y_i)(1)-c\,L(X_i)(1)=0.$$

By hypothesis $L(Y_i)(1)=L(X_i)(1)$, and this value is nonzero by `nonzero`. Cancelling it gives $c=1$. Now $X_i$ is orthogonal to $Y_i-X_i$, and the Pythagorean identity gives $\|Y_i\|^2=\|X_i\|^2+\|Y_i-X_i\|^2$. Since $\|Y_i\|=\|X_i\|$, it follows that $\|Y_i-X_i\|=0$, so $Y_i=X_i$.

## Commutation on the span

The theorem `ellipticComparison` takes the first two parts from the lemmas above. For the third part, the hypotheses on unit evaluations and norms hold for every $i$, so `compare_line` gives $Y_i=X_i$ for every $i$. The proof then runs `Submodule.span_induction` over the span.

- **Toral generator $d_b$.** By hypothesis $d_b\circ T$ is the realization of $Y_{\iota(b)}$, which equals the realization of $X_{\iota(b)}$. The functional $e_b$ witnesses `Commutes`. The auxiliary restriction of $d_b$ is $e_b\circ j$ by hypothesis. Both source restrictions of the realization of $X_{\iota(b)}$ are $e_b\circ i$ by hypothesis.
- **Generator $h$ of the second kind.** Here the auxiliary restriction of $h$ is zero, and $h\circ T$ is the realization of a vector $v$ orthogonal to every $Y_b$. Since $Y_b=X_b$, the vector $v$ is orthogonal to every $X_b$. Then `off` shows that both source restrictions of its realization vanish, and the zero functional witnesses `Commutes`.
- **Zero, sums and scalar multiples.** The zero functional witnesses `Commutes` for the zero distribution. `restrict` is linear in the distribution, so adding or scaling the witnessing functionals gives a witness for a sum or a scalar multiple.
