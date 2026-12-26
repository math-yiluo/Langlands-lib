# Extending the Jacquet action

`starDistributionDescent` proves `StarDistributionDescentStatement` (module `Langlands.Endoscopy.CoTempered.StarDistributionDescent`) for all universe levels `u v w b`. The statement and its sources are described on the page of that module.

Write $E(a)(j)=e_j(a)$ for `LinearMap.pi eval` and $T(x,y)(j)=b_j(x,y)$ for `tensor pair`. The proof treats the two families of columns at once. Its column indices form the disjoint union $U\sqcup(X\times Y)$:

- the index $p\in U$ has source column $E(\delta_p)$ and target column $E(J\delta_p)$;
- the index $(x,y)$ has source column $T(x,y)$ and target column $T(Fx,y)+T(x,Gy)$.

## The auxiliary lemma

The private lemma `descendColumns` takes two families $\mathrm{src},\mathrm{dst}\colon I\to(R\to\mathbb C)$. It assumes that for every $j\in R$ and every finite $s\subseteq I$ there are finitely many $q_1,\dots,q_n\in R$ and $c_1,\dots,c_n\in\mathbb C$ with
$$
\mathrm{dst}_i(j)=\sum_l c_l\,\mathrm{src}_i(q_l)\qquad(i\in s).
$$
It concludes that some linear map $K$ on $R\to\mathbb C$ satisfies $K(\mathrm{src}_i)=\mathrm{dst}_i$ for every $i\in I$.

Let $f$ and $g$ be the linear maps from finitely supported functions $x\colon I\to_0\mathbb C$ to $R\to\mathbb C$ given by the linear combinations (`Finsupp.linearCombination`) of the source and target columns. Suppose $f(x)=0$. Fix $j\in R$ and apply the hypothesis at $j$ to the support of $x$. Interchanging the two finite sums gives
$$
g(x)(j)=\sum_i x_i\,\mathrm{dst}_i(j)=\sum_i\sum_l c_l\,x_i\,\mathrm{src}_i(q_l)=\sum_l c_l\,f(x)(q_l)=0 .
$$
Hence the kernel of the range restriction of $f$ lies in the kernel of $g$. `LinearMap.liftOfSurjective` then factors $g$ through the range of $f$. `LinearMap.exists_extend` extends the factored map from this subspace to all of $R\to\mathbb C$, which is possible over the field $\mathbb C$. The extension $K$ satisfies $K(f(x))=g(x)$ for every $x$, and $x=\delta_i$ gives $K(\mathrm{src}_i)=\mathrm{dst}_i$.

## The theorem

The hypothesis of `descendColumns` for the combined columns follows from `Descent F G J eval pair`. Given $j$ and a finite set $s$ of indices in $U\sqcup(X\times Y)$, apply `Descent` at $j$ to the left part `s.toLeft` and the right part `s.toRight` of $s$. Its single list $q,c$ gives the expansion for indices of both kinds. A relation in the kernel of $f$ may mix the two kinds of columns, and this is why the list must be common to both families.

The map $K$ obtained in this way satisfies $K\,T(x,y)=T(Fx,y)+T(x,Gy)$ for every pair $(x,y)$, which is `DividedTransfer.Compatible F G K (tensor pair)`. The linear maps $K\circ E$ and $E\circ J$ on $U\to_0\mathbb C$ agree on every basis vector $\delta_p$, so they are equal by extensionality on the free basis. Hence $K(E a)=E(J a)$ for every $a$.
