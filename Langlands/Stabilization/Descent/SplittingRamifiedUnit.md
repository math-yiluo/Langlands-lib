# The compact argument for a ramified endoscopic datum

`SplittingRamifiedUnitStatement` gives the lifting, hyperspecial invariance and cancellation steps on p. 777 of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.2.1(ii). The ambient place is good. The endoscopic datum for the Levi may be ramified there.

## Lifting rational integral points

In the notation of MW, the map of tori is

$$
T_\sharp=T/Z(G)^\theta \longrightarrow T^M_\sharp=T/Z(M)^\theta
$$

with connected kernel $Z(M)^\theta/Z(G)^\theta$. The first conclusion is a general form of the lifting argument for this map. It uses the integral groups over the maximal unramified extension, as defined by `Langlands.Endoscopy.Weighted.unramifiedUnit`.

Let $F$ be a nonarchimedean local field of characteristic zero and $\Gamma$ its absolute Galois group. In the Lean statement `G` and `H` are the source and kernel groups of the map, respectively. For the application they are $T_\sharp$ and $Z(M)^\theta/Z(G)^\theta$. Both are allowed to be connected reductive with reductive integral models `M` and `N`. Let $J$ and $J_0$ denote the corresponding unramified integral subgroups of their geometric points. There are equivariant homomorphisms $i$ from the kernel group into the source and $p$ from the source to a group $Q$ with $\Gamma$-action. The hypotheses require injectivity of $i$ and the equality $i(J_0)=J\cap\ker p$.

`fixedIntegralImage Γ J p` is $D=p(J)^\Gamma$. The assertion gives a lift in $J^\Gamma$ for every element of $D$. Thus it addresses rationality of integral lifts, taking membership in the geometric integral image as given. To identify $D$ with the full group $T^M_\sharp(\mathfrak o)$ one uses surjectivity over the unramified integral ring and descent of integral points.

## The twisted unit and vanishing

`RamifiedUnitCancellation` describes the rest of the argument in a `TwistedSpace` over a group of geometric points. Write $T$ for the abelian group of unramified integral torus points. It maps by $q$ onto $J$ and by $j$ into the group acting on the twisted space. The point $e$ induces the automorphism $\theta$ on $T$ via $j$. The automorphism commutes with Galois and fixes $\ker q$ pointwise. The subgroup $K$ contains $j(T^\Gamma)$, and $j(y)$ normalizes $K$ whenever $q(y)$ is rational. These are the integral torus and normalizer properties used on p. 777.

For $a\in T$ put $\gamma=j(a)e$ and $C=K\gamma$. The statement gives

$$
j(y)Cj(y)^{-1}=C \qquad\text{if }q(y)\in J^\Gamma.
$$

`TwistedSpace.conj` uses inverse conjugation, so its argument in Lean is $j(y)^{-1}$.

Let $\pi$ be the action of $D$ on a complex vector space containing $d$, which represents the transferred distribution. Assume $\chi(x)\pi(x)d=d$ for a nontrivial character $\chi$ of $D$. Let $r_C$ be a linear form indexed by the twisted unit, with the transport law

$$
r_{j(y)Cj(y)^{-1}}(\pi(x)d)=r_C(d)
\quad\text{when }q(y)\in J^\Gamma,\quad p(q(y))=x.
$$

Then $r_C(d)=0$. In MW this is the vanishing for the elliptic datum, with $\chi$ the restriction of $\omega_\sharp$ and $r_C$ the weighted evaluation. The nontriviality from the inertia calculation (3), the transfer transformation law, and transport of weighted evaluation enter as hypotheses. The reduction from a general relevant datum by induction of distributions is separate.

Source identifier `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`, VII.2.1, pp. 775–777.
