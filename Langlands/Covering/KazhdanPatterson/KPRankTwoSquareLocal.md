# Square summable estimates from a circle bound

`SquareLocal` requires a family of scalar functions $u_i(t)$ on the real line to satisfy
$$
|u_i(0)|\le B_i,\qquad |u_i(t)-u_i(0)|\le B_i |t|\quad (|t|\le1),
\qquad \sum_i B_i^2<\infty.
$$

`SquareLocal.of_circle` applies to real restrictions of entire functions $f_i$ for which all finite sums of $|f_i(z)|^2$ are bounded by one common constant on the circle of radius two about the origin. Take $B_i$ to be the circle average of $|f_i|$. The ordinary mean value formula bounds the value at zero. Subtracting this formula from the generalized mean value formula for $f_i(w)$ introduces the factor
$$
\frac{z}{z-w}-1=\frac{w}{z-w}.
$$
For $|w|\le1$ and $|z|=2$ this has absolute value at most $|w|$, yielding the required difference bound.

To show square summability, average $2 B_i |f_i| \le |f_i|^2+B_i^2$. This bounds $B_i^2$ by the circle average of $|f_i|^2$. The average commutes with finite sums, so their common bound gives summability of the nonnegative squares.
