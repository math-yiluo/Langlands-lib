# Endoscopic character descent for a relevant inducing Levi

`RelevantDescentStatement` is the descent step for the relevant case in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.4, proposition (i), p. 1193 and proof on p. 1194. Suppose $R'$ is
elliptic relevant for $\tilde R\subseteq\tilde M$, and $\pi'$ on $M'$ is
induced from the stable $\sigma'$ on $R'$. Normalize transfer on $M'$ and
use the induced normalization on $R'$ and then on $L'$. The character
identity is conditional on the stable descent formula and that compatibility
of transfer with the constant terms. Its coefficients and regrouping use
the two projections of `DescentFibreStatement` with one translate fixed.

## Coordinates

Take $Z=Z(\hat R')^{\Gamma_F}$ in the coordinates `RelevantCentres.fixed`
on the matrix datum of $R'$, and $T=Z^0$. Use the identification of the
connected fixed centres given by ellipticity. In $T$, write $A,B,C_L$ for
the intersections with the centres of the ambient dual group and the two
intermediate Levi groups $M,L$. `D s`, `F`, `H l t` denote the full fixed
centres of $G'(s),M',L'(t)$ in $Z$. The finite Levi index type lists the
complementary terms of the descent sum. We use the common Euclidean split
components in `Weighted.DescentComplementary`, with `descentD` and
`descentE` in the measure normalization of `Weighted.DescentCoefficients`.
In particular, at a contributing pair $(s,L)$,
$$
 e_s(L)=d_R^G(M,L)/[F\cap H_{Lt}:D_s].
$$

Choose origins with $M'$ the base translate. In coordinates on $T/A$,
`project` is $q_L=(q_M,q'_L)$ to $T/B\times T/C_L$. `occurs` means
$q_M(s)=1$ and $t=q'_L(s)$ belongs to the elliptic support over $L$.
The centre hypotheses are $A\le B\cap C_L$, $BC_L=T$, and finite
$[B\cap C_L:A]$. They give the surjection used in (1) of p. 1194.
The conclusion includes an elliptic extension of every supported $t$.

`Compatible` records the geometric inputs on the given supports. Every
simultaneous lift occurs upstairs, $D_s\le F\cap H_{Lt}$ there, and
$D_s T=Z$. The original centres in $T$ lie in their endoscopic
counterparts. For the three matrix weights relative to $R'$ assume the
fixed-centre expressions of `LeviCoefficientStatement`, namely
$$
 i_{R'}(G,G'(s))=[D_s\cap T:A]^{-1},\qquad
 i_{R'}(M,M')=[F\cap T:B]^{-1},\qquad
 i_{R'}(L,L'(t))=[H_{Lt}\cap T:C_L]^{-1}.
$$
Data and maps outside the supports have no effect. The coefficient
conclusion for any $a$ is
$$
 \sum_{s\text{ occurring}} i_{M'}(G,G'(s))\,e_s(L)\,a(q'_L(s))
 =d_R^G(M,L)\sum_t i_{R'}(L,L'(t))\,a(t).
$$
This is the spectral use of the calculation in II.1.14(4)–(6) cited on p. 1194.

## Characters

`RelevantTests` uses transfer rows on orbital classes and takes the stable
projections of their representatives. The single-group characters supplied
by the trace formula enter as non-invariant Fourier coefficients for
$\pi'$ and $\sigma'$ at heights $X$ and $Y$. `upperValue` and `lowerValue`
apply `CharacterMaps.invariant` and then `StableSystem.stable`, using the
respective inducing Levi in each subtraction. The values use the chosen lifts
of stable classes. The stability result of X.4.3 justifies their independence
from those lifts in the intended application.

`StableDescent` is the stable descent expansion on p. 1194 after identifying
the contributing Levi indices and omitting terms with zero constant term.
Its stable character on $L'(t)$ is evaluated on $(f^{G'(s)})_{L'(t)}$.
The transfer hypothesis identifies this input with $(f_L)^{L'(t)}$ in
the stable quotient. The theorem requires integrability of the latter
character as a function of $Y$ for each supported $t$. It proves
integrability of the endoscopic sum and the formula
$$
 I_{M'}^{G,\mathcal E}(\pi',\lambda,X,f)=
 \sum_L d_R^G(M,L)\int_{Y_M=X}
 I_{R'}^{L,\mathcal E}(\sigma',\lambda,Y,f_L)\,dY.
$$
The measure parameter is the fibre measure of X.4.2 in the archimedean
case and counting measure on the fibre in the non-archimedean case. The
formula works with the same chosen measure throughout. This step does not
construct the geometric supports or establish stable descent on a single
group.
