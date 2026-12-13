# Row expansion and a grid of logarithmic scales

In `complexCoordinateNormalization`, expand each row of the complex matrix
$M$ of $T$ as its real part plus $\mathrm i$ times its imaginary part.
Multilinearity writes the determinant as a sum over $2^m$ Boolean choices,
one per row. Each summand is the corresponding real determinant times a
complex factor of modulus one. By the triangle inequality, a choice with
maximal absolute real determinant satisfies
$|\det M|\le 2^m|\det M_{\mathrm{chosen}}|$.

Put $N=B(n+1)$. For each coordinate take
$j_i=\lfloor\log s_i+N\rfloor$, which lies between $0$ and $2N$, and
$r_i=\exp(j_i+1-N)$. Then $s_i<r_i\le e s_i$. Define $Q$ by taking the
chosen part in coordinate $i$ and dividing by $r_i$. This gives
$\|Qy\|_\infty<1$. Multiplying row $i$ of the matrix of $QT$ by $r_i$
recovers row $i$ of the chosen real matrix. Hence
$$
 |\det M|\le 2^m e^m |\det(QT)|\prod_i s_i.
$$
The family of all these maps has $2^m(2N+1)^m$ indices. The proof takes
$C$ to be the larger of $2^m e^m$ and $[2(2B+1)]^m$, bounding both the
determinant loss and the coefficient in the count.
