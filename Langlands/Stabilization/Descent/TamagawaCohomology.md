# Exactness and the integral lifts in the calculation of \(\lvert P_0\rvert\)

`TamagawaCohomologyStatement` gives the cohomological steps used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.11, pp. 901–903. It works with discrete coefficient
groups and continuous cochains in the model `CoeffComplex` of
`Langlands.Stabilization.TwistedElliptic.TotalZero`.

Write $D=(A\xrightarrow{f}B\xrightarrow{g}C)$ in degrees $-2,-1,0$.
For the topological group $\Gamma$ assume the three actions are continuous
on discrete coefficients. `Tamagawa.first` places $A$ in degree $-1$,
and `Tamagawa.lastTwo` places $B,C$ in degrees $-1,0$. Write $H^0$
for total cohomology. If $H^2(\Gamma,A)=0$, the sequence
\[
 H^1(\Gamma,A)\xrightarrow{q_1} H^0(\Gamma,[B\to C])
 \xrightarrow{\iota} H^0(\Gamma,D)\to 1
\]
is exact at the middle and right groups. Here `qOne` uses $f$ on
the middle term and `inclusion` embeds the two-term complex into $D$.
`VanishesTwo` spells out the vanishing hypothesis by asking for a
locally constant primitive of each locally constant two-cocycle.

The global application on p. 902 uses the adelic classes of the tori
$\bar S_{\rm sc},S_{\rm sc},(1-\theta)S$. The vanishing for the first
term is the Tate–Nakayama input from ellipticity there. This gives the
sequence $Q_1\to Q\to H^0_{\rm ab}(\mathbb A_F/F;I^\star\backslash G)\to 1$.

For the local calculation (7) on p. 903 one also has a complex $R$ in
degrees $-1,0$, with continuous actions on discrete coefficients, and a
map $\varphi:R\to[B\to C]$ bijective in degree $-1$ and surjective in
degree zero. Let $K$ be its kernel in degree zero. `VanishesKernelOne`
expresses $H^1(\Gamma,K)=0$ by requiring a primitive in $K$ for every
continuous one-cocycle with values in $K$. Under this additional hypothesis
both $H^0(\varphi)$ and $\iota\circ H^0(\varphi)$ are surjective.

In (7) the middle map of coefficient groups is the identity on
$T^\star_{\rm sc}$ and the last map comes from $1-\theta$ with connected
kernel. The two local vanishing inputs are those cited from [48],
Lemma C.1.A, on p. 903. Construction of the tori and verification of
the vanishing inputs for arithmetic coefficients lie outside this
cochain implication.
