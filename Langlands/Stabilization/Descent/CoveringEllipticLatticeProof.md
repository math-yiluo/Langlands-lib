# Ellipticity and integral descent of characters

`Langlands.Stabilization.Descent.coveringEllipticLattice` proves `CoveringEllipticLatticeStatement` from `Langlands.Stabilization.Descent.CoveringEllipticLattice`.

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.4.5, proof of (4), p. 809, ellipticity of $\mathbf G'$ gives
$X^*(G)^{\Gamma}\simeq X^*(Z(\widehat G)^{\Gamma,0})=X^*(Z(\widehat{G'})^{\Gamma,0})\simeq X^*(G')^{\Gamma}$, and hence $\operatorname{covol}(\mathcal A_{G,\mathbb Z})=\operatorname{covol}(\mathcal A_{G',\mathbb Z})$. The forward direction below gives this integral isomorphism in character coordinates. The reverse direction recovers the centre inclusion from bijectivity of the character pullback.

Throughout, $r:P\to Q$ is the equivariant surjection of character modules, and
$f=\texttt{characterPullback}\ \rho\ \tau\ r\ hr$ sends an invariant functional $\chi:Q\to\mathbb Z$ to $\chi\circ r$. The auxiliary lemmas are private and live in the namespace `EllipticLattice`.

## From ellipticity to bijectivity (`vanishes`, `pullback_bijective`)

Injectivity of $f$ follows from surjectivity of $r$: two functionals that agree after composing with $r$ agree on $Q$.

For surjectivity, let $\chi:P\to\mathbb Z$ be invariant. Consider the family

$$
F(z)(x)=\exp(z\chi(x)),\qquad z\in\mathbb C,\ x\in P.
$$

Each $F(z)$ is a homomorphism $P\to\mathbb C^\times$ fixed by $\Gamma$, because $\chi$ is invariant. Thus $F(z)$ lies in `fixedDual ρ`. The topology of `fixedDual ρ` is induced by the evaluation coordinates, and each coordinate $z\mapsto\exp(z\chi(x))$ is continuous. Hence $F$ is continuous. Since $F(0)=1$ and $\mathbb C$ is connected, $F(1)$ lies in the identity component of `fixedDual ρ`.

The hypothesis `ellipticCentreInclusion ρ r` then gives $\exp(\chi(x))=1$ for every $x\in\ker r$. As $\chi(x)$ is an integer, hence real, and the real exponential is injective, $\chi(x)=0$. So $\chi$ vanishes on $\ker r$ (lemma `vanishes`).

The functional $\chi$ therefore factors through $P/\ker r$. Composing with the inverse of the isomorphism $P/\ker r\simeq Q$ induced by $r$ gives an integral functional $\psi$ on $Q$ with $\psi\circ r=\chi$. For $g\in\Gamma$ and $y=r(x)\in Q$,
$\psi(\tau(g)y)=\psi(r(\rho(g)x))=\chi(\rho(g)x)=\chi(x)=\psi(y)$. So $\psi$ is invariant and $f(\psi)=\chi$.

## From surjectivity back to the centre inclusion (`torsion_of_vanishes`, `inclusion_of_pullback`)

This direction uses that $P$ is finitely generated. Suppose $f$ is surjective, and let $x\in\ker r$. Every invariant functional on $P$ has the form $\psi\circ r$ and so vanishes at $x$.

Let $P_\Gamma$ be the coinvariants and $T$ its torsion submodule. Any functional $\varphi$ on $P_\Gamma/T$ gives the invariant functional $\varphi\circ(P_\Gamma\to P_\Gamma/T)\circ(P\to P_\Gamma)$ on $P$. So every functional on $P_\Gamma/T$ vanishes at the image of $x$. The module $P_\Gamma/T$ is finitely generated and torsion-free, hence free over $\mathbb Z$ and reflexive. Evaluation into its double dual is injective, so the image of $x$ in $P_\Gamma/T$ is zero. Thus the class of $x$ in $P_\Gamma$ is torsion (lemma `torsion_of_vanishes`).

Let $\kappa$ lie in the identity component of `fixedDual ρ`. By `Langlands.Endoscopy.LocalDuality.componentDuality` there is an isomorphism $e$ from the component group to the character group of the torsion of $P_\Gamma$ with $e(\texttt{component}\ \rho\ \kappa)=\texttt{torsionRestriction}\ \rho\ \kappa$. The component of $\kappa$ is trivial, so its restriction to torsion is trivial. Evaluating at the torsion class of $x$ gives $\kappa(x)=1$. This is `ellipticCentreInclusion ρ r`.

## Dual lattices and covolumes

Under the centre inclusion, $f$ is a linear isomorphism, and so its dual $f^\vee:\mathcal A_{G',\mathbb Z}\to\mathcal A_{G,\mathbb Z}$ (`f.dualMap`) is bijective. For any integral linear map $j$ from `centreLattice τ` to a normed additive group $E$, surjectivity of $f^\vee$ gives
$\operatorname{range}(j\circ f^\vee)=\operatorname{range}(j)$ (`LinearMap.range_comp_of_range_eq_top`). The two `ZLattice.covolume` values are then evaluations at the same submodule for the same measure, and so they are equal.

## Hypotheses used

The statement assumes $P$ and $Q$ finitely generated. Only finite generation of $P$ is used, in the converse direction: it makes the coinvariants finitely generated, and it is a hypothesis of `componentDuality`. The forward direction and the covolume equality use only surjectivity and equivariance of $r$.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, Progress in Mathematics 317, Birkhäuser, 2016, VII.4.5(4), pp. 808–809.
