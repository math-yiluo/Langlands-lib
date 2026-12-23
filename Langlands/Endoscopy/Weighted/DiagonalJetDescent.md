# Descent of prescribed jets on the marked fibres

For a side of a diagonal pencil over the finite field $k$, write $K$ for the splitting field and $B$ for the set of $K$-points above the parameter origin. For $n\ne 0$, `DiagonalPencil.jet` records the coefficients of orders $0,\ldots,N-1$ of an element of the descended chart ring at every point of $B$. This is a $k$-linear map. Its range consists precisely of the tuples $y$ satisfying

$$y_j(Fo)=F(y_j(o))\qquad(o\in B,\quad 0\le j<N),$$

where $F$ is arithmetic Frobenius. This is `mem_range_jet_iff`. The fibre and the use of the same parameter at each branch come from `DiagonalBranch`.

The proof derives the criterion directly from the two actions in `DiagonalFibreAction`. Necessity follows by transporting coefficients. For sufficiency, first interpolate a single function on $B$ over $K$. Two distinct algebra maps differ on some element of the chart ring. An affine linear change sends its values at these maps to one and zero. Taking products gives the indicator of each point, and summation gives the prescribed values.

Frobenius generates the finite Galois group, so compatibility holds for every automorphism. Multiply the interpolant by a scalar $c$ of field trace one and sum its Galois translates. At each point $o$ the summand for $\sigma$ evaluates to $\sigma(c)y(o)$. The resulting element of the fixed ring therefore has the required values. This argument allows $[K:k]$ to be divisible by the characteristic.

Finally, given a lift through order $N-1$, the error at order $N$ again satisfies Frobenius compatibility. Lift this error by the constant-term argument and multiply the correction by the $N$th power of the parameter. Its expansion is divisible by $X^N$ at every branch and has exactly the desired coefficient at order $N$. Induction starting from the empty tuple gives `exists_jet`.
