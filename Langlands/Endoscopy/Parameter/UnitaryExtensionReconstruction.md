# Reconstruction of unitary L-group sections

`Langlands.Endoscopy.Parameter.UnitaryExtension.reconstruction` proves
[`ReconstructionStatement`](UnitaryExtension.md). Let $H$ have index two in
$W$, choose $c\notin H$, and set $\gamma(h)=c^{-1}hc$ and $d=c^2\in H$.
For $N>0$ write $G=\mathrm{GL}_N(\mathbb C)$. The action $\alpha$ of $W$ on
$G$ is trivial on $H$ and equals `theta N` (denoted $\theta$) off $H$.

## The two cosets

Write a section of $G\rtimes_\alpha W\to W$ as $s(w)=(f(w),w)$, with
$\rho=f|_H$ and $C=f(c)$. Since $H$ acts trivially, multiplication gives
$f(hc)=\rho(h)C$. Every $w\notin H$ has $wc^{-1}\in H$ by the index-two
multiplication rule. Thus `Section.left_eq_reconstruct` recovers the matrix
coordinate everywhere by
$$
f(w)=\begin{cases}
\rho(w)& w\in H,\\
\rho(wc^{-1})C & w\notin H.
\end{cases}
$$
Applying $s$ to $hc=c\gamma(h)$ and $cc=d$ and taking first coordinates
proves `Section.relations`, namely
$$
\rho(h)C=C\theta(\rho(\gamma(h))),\qquad C\theta(C)=\rho(d).
$$

## Sufficiency

Conversely, fix a homomorphism $\rho:H\to G$ and a matrix $C\in G$ satisfying
these relations. Define $f$ by the displayed formula. The two evaluations
`reconstruct_coe` and `reconstruct_mul_c` give $f(h)=\rho(h)$ and
$f(hc)=\rho(h)C$. In particular $f(1)=1$ and $f(c)=C$.

Writing $w=k$ or $kc$ with $k\in H$ and using multiplicativity of $\rho$
gives $f(hw)=\rho(h)f(w)$ in both cases. For left multiplication by $c$,
use surjectivity of $\gamma$ to write $k=\gamma(h)$. Then
$$
f(ck)=f(hc)=\rho(h)C=C\theta(\rho(k)),
$$
and the other case uses both relations in order to obtain
$$
f(ckc)=f(hd)=\rho(h)\rho(d)=\rho(h)C\theta(C)
=C\theta(\rho(k)C).
$$
Thus $f(cw)=C\theta(f(w))$. Splitting $x$ as $h$ or $hc$ now proves
`reconstruct_mul`, the identity $f(xy)=f(x)\alpha(x)(f(y))$.
This is exactly the first coordinate of multiplicativity for
$w\mapsto(f(w),w)$. The second coordinate is the identity, so the map is
a section with the prescribed $\rho$ and $C$.

## Origin and scope

This argument isolates the group identities used by C. P. Mok in
*Endoscopic classification of representations of quasi-split unitary groups*,
`mok-1206-0882-v5`, PDF SHA-256
`48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
See §2.1 p. 7 for the action and §2.2 pp. 11–13, (2.2.3) and the proof of
Lemma 2.2.1 for the lift, its square and its conjugation convention.
The direct two-coset argument works for abstract groups and actual sections.
It makes no assertion about admissibility or conjugacy classes of parameters.
