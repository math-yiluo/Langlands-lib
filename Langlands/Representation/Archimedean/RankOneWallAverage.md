# The transverse equation after testing in the central directions

Let $U$ be open in a finite dimensional real vector space with nondegenerate
bilinear form $C$, and $V$ open in the real line. Use an s-finite Borel
measure $\mu$ in the central directions and Lebesgue measure in $q$.
`rankOneWallTest` is the separated test $a(z)\varphi(q)$.
For a density $\theta$ locally integrable on the full product write

$$
 A_a(q)=\int a(z)\theta(z,q)\,d\mu(z),\qquad
 H_a(q)=k^{-1}(\lambda A_a(q)-A_{\Delta_C a}(q)).
$$

These are `rankOneWallAverage` and `rankOneWallSource`, with real $k\ne0$,
complex $\lambda$ and the central Laplacian defined using a basis and its
$C$-dual. The integrals use Lean's total integral convention.

Suppose a distribution $S$ agrees with the density on tests supported off
$q=0$ and satisfies $S(kRf+\Delta_C f)=\lambda S(f)$, where
$R=4q\partial_q^2+2\partial_q$. Then `rankOneWallAverage_equation` gives
integrability and vanishing integral of $A_aR\varphi-H_a\varphi$ on the
line. Indeed the central operator preserves supports by locality of the
second derivative, and multiplication by a normal function is constant on
central sections. Thus `eq_ofFun_of_rankOneWallEigen` applies. Applying the
operators to separated tests and using Fubini gives the formula.

Suppose $0\in V$ and on $0<t<r$ the functions $tA_a(\pm t^2)$ are given by
$C^2$ functions $F_\pm$ on the line satisfying
$F_\pm''(t)=\pm tH_a(\pm t^2)$. Then `deriv_eq_of_rankOneWallAverage`
gives $F_+'(0)=F_-'(0)$. A real smooth bump equal to one at zero with
compact support inside $V\cap(-r^2,r^2)$ gives the test needed by
`deriv_eq_of_rankOneRadialTranspose`. Its first two derivatives vanish off
that interval, so restriction to the interval preserves the integral.
