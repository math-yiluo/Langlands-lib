# Reflecting a polynomial at a unit root

`circleSquare` proves `CircleSquareStatement` by induction on the degree.
With no unit roots take $d=1$. Otherwise write $q=(X-x)p$ with $|x|=1$.
On the unit circle the hypothesis becomes
\[
 (z-x)p(z)=|z-x|h(z),\qquad h(z)=k(z)|p(z)|.
\]
The reflection $w=x^2/z$ satisfies $x(z-x)=-z(w-x)$, so the two chord
lengths agree. For $z\ne x$, comparing the identities at the two ends
and cancelling $z-x$ gives
\[
 -z p(z)h(w)=x p(w)h(z).
\]
By continuity and density this holds at $z=x$ as well, where $w=x$.
Since $x$ and $k(x)$ are nonzero, it forces $p(x)=0$.

Write $q=(X-x)^2 u$. The identity $(z-x)^2=-zx|z-x|^2$ follows from
complex conjugation on the circle. Cancelling the squared chord length
away from $x$ and extending by continuity shows that $u$ satisfies the
same hypothesis with $k(z)/(-zx)$ in place of $k(z)$. Induction on $u$
then supplies the factorization after absorbing $X-x$ into the square root.
