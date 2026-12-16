# Orders of changes of form

For a change $b$, write $N(b)$ for the norm from the fixed field to the rationals. Then `changeOrder` is $v_p(N(b))$. The full field is quadratic over the fixed field, so the norm in the full field is $N(b)^2$ by transitivity. Its Witt order is twice `changeOrder`.

The lemma `evenAt_of_periodDet` uses the determinant relation
$$
 N(b)^2 e^2 o = d^m g z N(b_0)^2
$$
in the fraction field of the Witt vectors, with nonzero factors and $4\mid m$. Here $e,o$ stand for evaluation and operator determinants, $g$ for the rational Gram determinant and $z$ for the full norm of the returned factor. The hypotheses on the orders are $v(g)=v(o)+2t$ and $v(z)=2s$, with $t$ even if Frobenius exchanges the quadratic embeddings. The real norm test for $b_0$ is assumed equivalent to Frobenius fixing the chosen embedding or $v(e)+s$ being even.

At an unramified split prime the two local norm tests and this real test hold. At an inert prime, taking orders, cancelling $v(o)$ and dividing by two shows that
$$
 v_p(N(b)) \equiv v_p(N(b_0))+v(e)+s \pmod 2.
$$
Indeed $m v(d)/2$ and $t$ are even. The unramified norm criterion now says that the local norm test for $b$ holds precisely when the local test for $b_0$ and its real test have the same truth value.
