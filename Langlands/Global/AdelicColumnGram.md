# Finite Gram bounds for adelic columns

Let $B$ be a finite-dimensional rational simple algebra in which each nonzero element is a unit. Write $A=\mathbb R\otimes B$ and $B_f=\mathbb A_f\otimes B$, with tensors over the rationals. Consider a function $q$ of two columns in $B^2$ with values in $B$, together with continuous functions $p$ and $w$ on pairs of columns over $A$ and $B_f$ with values in the respective algebras. Assume $p(rx,sy)=rs\,p(x,y)$ for real scalars $r,s$.

For a real linear equivalence $g$ and a finite continuous additive equivalence $k$, `RealizesColumnGram q p w g k` requires that $p$ and $w$ evaluated on the images under $g$ and $k$ of any two rational columns give the two extensions of their $q$ value. Fix a rational basis $b$ of $B^2$ and also require that $g,k$ jointly preserve `columnHaar b`.

`hasAdelicColumnGram` supplies uniform compact sets $U,K$ and a finite subset $S$ of $B$. Each such transformation admits independent rational columns $x,y$ and a real $s\ge1$ with
$$
 s g(x_\infty),s^{-1}g(y_\infty)\in U,\qquad k(x_f),k(y_f)\in K,\qquad q(x,x),q(x,y)\in S.
$$
If $q(x,x)\ne0$ then $s=1$ and $q(y,y)\in S$ as well.

The proof extends the finite Gram argument in `HermitianColumnGram`. Take the short columns from `exists_adelic_short_columns`. The unscaled first column and both reciprocally scaled columns lie in a fixed real ball. The real mixed pairing is unchanged by reciprocal scaling. Thus the first self-pairing and the mixed pairing lie in `boundedGramValues`, which is finite by `finite_rational_levels` applied to the compact images of pairs of columns. When the first self-pairing is nonzero, dividing the norm of the scaled self-pairing by the norm of its unscaled real value gives $s^2$. There are only finitely many denominators and the numerator is bounded on a compact set. This bounds $s$ uniformly in this case. Enlarge the real ball to contain the unscaled second column and enlarge $S$ by the resulting finite set of values, allowing scale one.
