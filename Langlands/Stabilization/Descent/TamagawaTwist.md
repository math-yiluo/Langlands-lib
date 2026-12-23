# Restricting the character map to the fixed lattice

`Langlands.Stabilization.Descent.TamagawaTwistStatement` states the lattice
calculation behind Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.7.14, p. 914. It is derived from the calculation of
(6.4.14) in Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Astérisque
255, pp. 100–101.

Let $A$ be a finite free abelian group, $\theta$ an automorphism and
$f:A\to Y$ an additive map to an abelian group. Assume $f\theta=f$ and
injectivity of $f$ on $F=A^\theta$. Put $D=1-\theta^{-1}$, $B=D(A)$ and
$K=\ker f$. Then $B\subseteq K$. The two indices in the statement are

$$
j=[f(A):f(F)],\qquad k=[K:B].
$$

Here $B=(1-\theta)A$, so $K/B$ is the kernel of the map from the
coinvariants $A_\theta$ to $Y$. On $V=\operatorname{Hom}(A,\mathbb R)$
write $\delta$ for precomposition with $D$, which is `Tamagawa.splitDifference`.
With `Tamagawa.splitDet` the assertion is

$$
|\det(\bar\delta\mid V/\ker\delta)|=[A:F+B]=j k>0,
\qquad j=|\det(\bar\delta)|/k.
$$

The positivity rules out infinite indices, for which Lean uses zero. The
middle index is the order of the cokernel of $F\to A_\theta$ in the
Kottwitz–Shelstad calculation. Its factorization uses the intermediate
subgroup $F+K$ and $F\cap K=0$. This version only needs injectivity on
$F$ and invariance of $f$, and imposes no finite order condition on $\theta$.

In the application $A=X^*(G)^{\Gamma_F}$ and $f$ restricts characters to
$S_\theta$. The formula on p. 914 additionally identifies $k$ with the
order of the component group of
$\widehat T^{\widehat\theta,0}\cap Z(\widehat G)^{\Gamma_F,0}$.
The statement isolates the index computation and leaves this identification
and the geometric hypotheses on restriction separate.
