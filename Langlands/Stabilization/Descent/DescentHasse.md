# The simply connected cocycle in global descent

`DescentHasseStatement` isolates equations (9)–(11) of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.7,
pp. 891–892. The argument concerns the reverse inclusion in the image lemma.

The intended groups are $S=G_{\rm SC}(\bar F)$ and
$A=G_{\rm SC}(\mathbb A_{\bar F})$, with diagonal map $\iota$ and
$\Gamma=\Gamma_F$. The statement uses an arbitrary equivariant injection.
Each `DescentComponent` gives a local group $H$, a continuous map of
Galois groups $\rho:\Delta\to\Gamma$ and a compatible evaluation map
$A\to H$. Its `localClass` restricts a locally constant global class
and evaluates the coefficients. `Trivializes` requires the evaluated
cocycle to be the boundary of the indicated element and to be central.
Write $\partial t(\sigma)=t\sigma(t)^{-1}$.

The cochains $\alpha,\delta$ are locally constant with values in $S$.
The assumptions include (7) and the formula for $\alpha$ after projecting
$\beta$ to $A$, namely
$$
\iota\delta=\partial x\,\beta\kappa\gamma,\qquad
\iota\alpha(\sigma)=m\beta(\sigma)^{-1}\sigma(m)^{-1}.
$$
At each argument $\delta$ commutes with $\alpha$ and its image commutes
with $m$. The central cocycles $\kappa,\gamma$ have local trivializations
$k_v,g_v$ respectively. Assume the neutral fibre of localization on
locally constant $H^1(\Gamma,S)$ consists of the neutral class.

The conclusion gives a locally constant cocycle $c=\alpha\delta$ with
$\iota c(\sigma)=m\partial x(\sigma)\kappa(\sigma)\gamma(\sigma)\sigma(m)^{-1}$.
At each place it is the boundary of $t_v=(mx)_v k_v g_v$. There is a
single $Y_{\rm sc}\in S$ with $c=\partial Y_{\rm sc}$ and
$(\iota Y_{\rm sc})_v=t_v h_v$ for some $h_v\in H_v^{\Delta_v}$.

This conditional formulation takes the choice of $m,\alpha$ obtained via
[46, theorem 2.2] in MW and the Hasse principle from [51, theorem 1.6.9]
in MW as inputs. It does not assert those arithmetic results.
