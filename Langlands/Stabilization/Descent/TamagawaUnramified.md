# Unramified local cohomology and volume

`Langlands.Stabilization.Descent.TamagawaUnramifiedStatement` derives the
cohomological count and volume in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.7.12(1)–(2), pp. 904–905, from the
two short exact sequences over the maximal unramified extension used there.

Let $\Gamma$ be a compact topological group with a generator $\sigma$ as in
`ProfiniteCohomology.IsZHatGenerator`. Its powers are dense and it maps to
$1$ in a continuous cyclic quotient of each positive order. Use smooth
modules over a commutative ring $k$ and continuous cohomology with discrete
coefficients. Take short exact sequences

$$
A_1\longrightarrow A_2\longrightarrow A_3,\qquad
B_1\longrightarrow B_2\longrightarrow C,
$$

an isomorphism $e:A_1\simeq B_2$ and finite $C=B_3$. Assume
$H^1(A_2)=H^1(B_1)=H^2(B_1)=0$. Write $g:H^0(A_2)\to H^0(A_3)$ for the
induced map. For any submodule $N\subseteq H^0(A_2)$, `Tamagawa.integralMap`
is the induced map on the quotients by $N$ and $g(N)$, and
`Tamagawa.integralCoker` is its cokernel $E$.

There is an isomorphism $E\simeq H^1(C)$ sending the class of $y$ to the
image of $\delta_A y$ under $H^1(A_1)\to H^1(C)$ induced by $e$ followed
by $B_2\to C$. Thus $|E|=|C^\Gamma|$, using the procyclic count for finite
modules. If $E$ embeds in a measure space with measurable singletons of mass
$|C^\Gamma|^{-1}$ on the image, that image has measure one.

## Application at a place outside the auxiliary set

Here $\Gamma=\Gamma_v^{\mathrm{nr}}$, and $A$ consists of the integral
points over $\mathfrak o_v^{\mathrm{nr}}$ of $T_\star^\theta$, $T_\star$ and
$(1-\theta)(T_\star)$ respectively. The second sequence takes the connected
part of $T_\star^\theta$ and its quotient on these points. The image of the
integral points of $T_{\star,\mathrm{sc}}$ plays the role of $N$. This gives
the cokernel on p. 905 before cancelling the simply connected images.

The geometric presentation by these modules, the vanishings for connected
tori, the identification of $C^\Gamma$ with
$(I^\star/\bar G^\star)(F_v)$, the injection into the local group and the
point mass from Labesse's normalization on p. 904 are separate inputs. The
statement permits any injection with the indicated masses.
