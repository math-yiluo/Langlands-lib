# Proof of exactness and the integral lifts

`tamagawaCohomology` proves `TamagawaCohomologyStatement` by continuous
cochains, for the two cohomology arguments of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.11,
pp. 902–903. Write $D=(A\xrightarrow{f}B\xrightarrow{g}C)$.

For exactness, a one-cocycle $u$ in $A$ gives $(f(u),1)$ in the last two
terms. Its image in $D$ is the total boundary of $(u,1)$. Conversely,
if $(1,b,c)$ is the total boundary of $(u,t)$, the first coordinate
says that $u$ is a one-cocycle. Dividing $(b,c)$ by $(f(u),1)$ leaves
the two-term boundary $(\sigma(t)/t,g(t))$. This proves the asserted
kernel equality.

Given a total cocycle $(a,b,c)$, the first component is a two-cocycle.
Take a locally constant primitive $u$ by the vanishing hypothesis on
$A$. Divide by the total boundary of $(u,1)$. The new first component
is trivial, so the other two components form a cycle of the subcomplex.
Its image represents the given class.

For the first local lift, the bijection $\varphi_{-1}$ lifts the middle
component uniquely to a locally constant one-cocycle $b$ in $R^{-1}$.
Choose any lift $c$ in $R^0$ of the last component. For $g_R$ the last
differential of $R$, form
\[
 a(\sigma)=g_R(b(\sigma))\big/(\sigma(c)/c).
\]
It lies in the kernel of $\varphi_0$ by the target cycle equation. Both
numerator and denominator are locally constant one-cocycles, hence so
is their quotient. The kernel vanishing supplies $t$ in that kernel
with $\sigma(t)/t=a(\sigma)$. Replacing $c$ by $tc$ preserves its image
and gives the missing cycle equation. The triple $(1,b,tc)$ is then a
cycle of $R$ whose image is the given cycle, so $H^0(\varphi)$ is
surjective. Composing with the surjectivity of $\iota$ proved above
gives the surjectivity of $\iota\circ H^0(\varphi)$.
