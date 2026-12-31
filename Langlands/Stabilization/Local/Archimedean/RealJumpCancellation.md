# Cancellation at a simple real wall

`RealJumpCancellationStatement` isolates the calculation for (9) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.8.2, printed pp. 1115–1116. Its inputs are local versions of the two
propositions in IX.4.1, pp. 1026–1027, and IX.4.3, p. 1043. The statement
concerns functions in charts and applies to the ordinary and endoscopic
weighted integrals once their jump and larger Levi identities are known.

In `RealWall` the split coordinate line is $X_1+rH_d$, with
$\alpha(X_1)=0$ and $\alpha(H_d)\ne0$. The compact chart uses $rH_c$ at the
Cayley transform. Both charts use real orthonormal coordinates. The symbols
$U$ are complex polynomials for constant coefficient differentiation.
The linear involution `reflection` models $w_d$ and `cayley` is the linear
identification $C$ on symbols. The coroot length $\ell=|\check\alpha|$ uses
the quadratic form on $\mathcal A_{\tilde M}$. The bit `splitClass` gives
$c(\eta_1)$, equal to one for two real classes of $H_c$ in its stable class
and zero for one. The geometric origin of these data is external to the
calculation.

For the ordinary split function $I$, let $L,K$ denote the functions for the
strictly larger Levi on the split and compact charts respectively. `Jump`
uses the modification
$$I^{\rm mod}(X)=I(X)+\ell\log|\alpha(X)|L(X).$$
This gives the source's formula in translated coordinates since
$\alpha(X-X_1)=\alpha(X)$. Write $a,b$ for the right and left limits of
$\partial_U I^{\rm mod}$ on the split line and $c$ for the right limit of
$\partial_{C(U)}K$ on the compact line. `Jump` asks for existence and
$$
w_dU=U\implies a=b,\qquad
w_dU=-U\implies a-b=2^{1+c(\eta_1)}\pi i\ell c.
$$
Only the positive compact limit from IX.4 is needed. The endoscopic inputs
$J,L',K'$ satisfy the same conditions with the same wall data, in particular
the same normalizations of measures on the two Cartans.

Assume the modified functions smooth on an open split set containing both
punctured rays near zero, with $L'=L$ there. Assume $K'=K$ on an open
compact-side chart containing the positive ray near zero. These equalities
express the induction used on p. 1116. Then `Matches` holds for $J-I$.
For every $U$ both limits of $\partial_U(J-I)$ exist and agree. The
statement does not assert any value on the wall or smooth extension across it.
