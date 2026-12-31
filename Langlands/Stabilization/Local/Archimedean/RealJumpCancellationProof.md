# Matching derivative limits at a simple real wall

`realJumpCancellation` proves `RealJumpCancellationStatement`, the calculation
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.8.2 (9), pp. 1115–1116. The two `RealWall.Jump` hypotheses
supply the local jump formulas from IX.4.1, pp. 1026–1027, and IX.4.3,
p. 1043. The equalities for the larger Levi on the two charts play different
roles in the proof.

**Split chart.** Write $I_m$ and $J_m$ for the modifications of $I$ and $J$.
On the open set $s$, the identity $L'=L$ cancels the logarithmic corrections,
so $J-I=J_m-I_m$. For every polynomial symbol $U$, `operator_difference`
gives
$$
\partial_U(J-I)=\partial_U J_m-\partial_U I_m \quad\text{on }s.
$$
For each monomial the proof inducts over the list of coordinates and then
over the number of partial derivatives in the current coordinate. Openness
turns the preceding identity into equality on a neighborhood of each point.
Locality of the Fréchet derivative and its subtraction rule give the next
identity, since all intermediate derivatives of the two modified functions
are smooth on $s$. Summing with the coefficients of $U$ proves the formula.

Write $a,b$ for the right and left limits of $\partial_U I_m$ along
$X_1+rH_d$, and $a',b'$ for those of $\partial_U J_m$. The line lies in $s$
for all sufficiently small nonzero $r$, so subtraction gives the two limits
$a'-a$ and $b'-b$ for $\partial_U(J-I)$. When $w_d U=U$, each modified
function has zero jump, hence these two differences agree.

**Compact chart.** When $w_d U=-U$, let $q,q'$ be the right limits of
$\partial_{C(U)}K$ and $\partial_{C(U)}K'$ along $rH_c$. Locality alone,
iterated for each monomial in `operator_congr`, carries $K'=K$ on the open
set $t$ to equality of these derivatives there. The positive ray lies in $t$
for small $r>0$, so uniqueness of the limit gives $q'=q$. The common jump
coefficient now gives
$$
(a'-a)-(b'-b)=(a'-b')-(a-b)
=2^{1+c(\eta_1)}\pi i\,|\check\alpha|\,(q'-q)=0.
$$

Finally, $w_d$ is a linear involution, so $U+w_dU$ is invariant and
$U-w_dU$ is anti-invariant. By linearity of `evalOp` in the symbol,
$\partial_U(J-I)$ is the half-sum of the corresponding derivatives.
Taking this half-sum on each side proves `RealWall.Matches` for every $U$
without prescribing a value on the wall.
