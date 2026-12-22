# Symmetric power traces and the standard plane

For $b$ in $\mathrm{SL}_2(\mathbb C)$ let $S_m(b)$ be `symChar m b`, the trace
of the degree $m$ symmetric power in `GlobalGL.arthurHom`. These are the
characters needed to specialize the mixed GL parameters of AGIKMS,
Corollary 4.5.3 and §7.6.

Writing the matrix entries as $a,b',c,d$ in row order, set $A=a+cX$ and
$B=b'+dX$. The $j$-th diagonal entry in degree $m$ is the coefficient of $X^j$
in $A^{m-j}B^j$. Since $cB=dA-1$, the interior entry of index $j+1$ in degree
$m+2$ is $a$ times entry $j+1$ in degree $m+1$, plus $d$ times entry $j$ in
degree $m+1$, minus entry $j$ in degree $m$. Summing with the two endpoints
proves `symChar_plane`,

$$S_{m+1}(b)\operatorname{tr}(b)=S_{m+2}(b)+S_m(b).$$

The initial values are $1$ and the trace of the plane. They also give invariance
under inversion by the same recurrence. At the Artin diagonal, direct evaluation
of the coefficients gives the string of powers of the norm with exponents
$m/2-j$ for $0\le j\le m$, as `symChar_diagonal` states.
