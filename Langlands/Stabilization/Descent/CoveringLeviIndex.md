# The Levi lattice index in the covering comparison

In Mœglin–Waldspurger (MW), vol. 2, VII.4.4, the proof of Proposition VII.4.3 needs the equality (7)
$\tau'(G)^{-1}\tau'(M)=\tau'(G_\star)^{-1}\tau'(M_\star)$ for a Levi subgroup $M$ of $G$ and its inverse image $M_\star$ in a covering group $G_\star$. MW reduce it to the same equality (8) for $G_\flat=Z\times G_\star\to G$ and $M_\flat$. The module `Langlands.Stabilization.Descent.CoveringLeviIndex` states the integral core of (8): the index computation of (10)–(11), together with the count of components that MW insert into (11). The module states this result and does not prove it.

## Character modules of dual centres

Write $P$ for the character module $X^*(Z(\hat G))$ of the dual centre with its action of $\Gamma$. This module is Kottwitz's fundamental group $\pi_1(G)$. Then $X^*(G)=\operatorname{Hom}(P,\mathbb Z)$ as $\Gamma$-modules, since $X^*(G)\simeq X_*(Z(\hat G)^0)$ (MW, p. 805). The module encodes the objects of VII.4.1 and VII.4.4 as follows.

* `invariantCharacters ρ` is the lattice $X^*(G)^{\Gamma}$ of $\Gamma$-invariant integral functionals on $P$.
* `centreLattice ρ` is $\mathcal A_{G,\mathbb Z}=\operatorname{Hom}(X^*(G)^{\Gamma},\mathbb Z)$ (VII.4.1, p. 796).
* `characterPullback ρ τ f hf` is composition with an equivariant map $f:P\to Q$, from invariant functionals on $Q$ to invariant functionals on $P$.
* For the restriction $r:P_M\to P_G$, which is dual to the inclusion $Z(\hat G)\subset Z(\hat M)$, `relativeLattice ρM ρG r hr` is the kernel $\mathcal A^G_{M,\mathbb Z}$ of $\mathcal A_{M,\mathbb Z}\to\mathcal A_{G,\mathbb Z}$ (p. 804).

The components of $Z(\hat G)^{\Gamma}$ are `Components ρ` from `Langlands.Endoscopy.LocalDuality.Components`. That group is the quotient of the fixed complex points $\operatorname{Hom}(P,\mathbf C^\times)^\Gamma$ by their identity component.

## The statement

`CoveringLeviIndexStatement` takes four finitely generated modules $P_G,P_M,Q_G,Q_M$ with actions of an arbitrary group $\Gamma$. They are the character modules of $Z(\hat G)$, $Z(\hat M)$, $Z(\hat G_\flat)$ and $Z(\hat M_\flat)$. The data and hypotheses are the following.

* The action on $P_M$ factors through a finite quotient. For the Galois group, the common stabilizer of a finite generating set is open by continuity and has finite index by compactness.
* $r:P_M\to P_G$ and $s:Q_M\to Q_G$ are equivariant and surjective.
* $c_G:Q_G\to P_G$ and $c_M:Q_M\to P_M$ are equivariant and $c_M$ is injective. They are dual to $\hat G\to\hat G_\flat$ and $\hat M\to\hat M_\flat$, and satisfy $r\circ c_M=c_G\circ s$.
* $c_M$ maps $\ker s$ onto $\ker r$.
* An injective equivariant map $k$ from the permutation module $\mathbb Z^\iota$ has image $\ker r$. Here $\Gamma$ acts on the finite set $\iota$ by `act` and on functions by $(g\cdot f)(i)=f(g^{-1}i)$.

For a Levi subgroup, $\ker(\pi_1(M)\to\pi_1(G))=Q^\vee_G/Q^\vee_M$ has the images of the simple coroots outside $M$ as a basis. The Galois action permutes this basis. Since $q:G_\star\to G$ maps coroots bijectively onto coroots, $c_M$ identifies the two kernels. MW use this when they remark that $\hat G$ and $\hat G_\flat$ have the same adjoint group (p. 805).

Let $c$ be the map $\mathcal A_{M_\flat,\mathbb Z}\to\mathcal A_{M,\mathbb Z}$ induced by $c_M$. The conclusion has three parts. First, $c$ maps $\mathcal A^{G_\flat}_{M_\flat,\mathbb Z}$ into $\mathcal A^G_{M,\mathbb Z}$. Second, $c$ is injective on $\mathcal A^{G_\flat}_{M_\flat,\mathbb Z}$. Third, the index $|B^G_M|=[\mathcal A^G_{M,\mathbb Z}:c(\mathcal A^{G_\flat}_{M_\flat,\mathbb Z})]$ satisfies

$$
|B^G_M|\,|\pi_0(Z(\hat M)^{\Gamma})|\,|\pi_0(Z(\hat G_\flat)^{\Gamma})|
=|\pi_0(Z(\hat G)^{\Gamma})|\,|\pi_0(Z(\hat M_\flat)^{\Gamma})|.
$$

The index is `AddSubgroup.relIndex` of the image in $\mathcal A^G_{M,\mathbb Z}$. Since the component groups are finite and nonempty, the equation also forces the index to be finite and nonzero.

## Relation to MW's computation

MW obtain $|B^G_M|=|B_M|\,|B_G|^{-1}$ from the exact sequence $1\to B^G_M\to B_M\to B_G\to1$ of cokernels. They insert this into $\operatorname{covol}(\mathcal A^{G_\flat}_{M_\flat,\mathbb Z})=\operatorname{covol}(\mathcal A^G_{M,\mathbb Z})\,|B^G_M|$, which is the first display of (11) (p. 805). The displayed identity above is the equality

$$
|B_G|\,|B_M|^{-1}=|\pi_0(Z(\hat M_\flat)^{\Gamma})|^{-1}|\pi_0(Z(\hat G_\flat)^{\Gamma})|\,|\pi_0(Z(\hat M)^{\Gamma})|\,|\pi_0(Z(\hat G)^{\Gamma})|^{-1}
$$

printed on p. 806, combined with $|B^G_M|=|B_M|\,|B_G|^{-1}$. Inserted into (11) and into (9) for $G$ and for $G_\flat$, it gives (8). The module does not state (9). That formula uses Kottwitz's computation of the Tamagawa number and the equality $\ker^1(F,Z(\hat G))=\ker^1(F,Z(\hat M))$ of [VI] 6.1. The module also does not state the covolume relation (11). That relation follows from the index by the scaling of covolumes under passage to a sublattice of finite index.

For the central isogeny $G_\flat\to G$ the map on cocharacter lattices of corresponding maximal tori is injective with finite cokernel. It carries the coroot lattice onto the coroot lattice for each of $G$ and $M$. Passing to the quotients gives injective $c_G$ and $c_M$ with finite cokernels. The statement omits the finite cokernel hypotheses because the relative index comparison only needs the common kernel of the Levi restrictions.

**Printed sequence.** On p. 806 MW print the exact sequence

$$
1\to\pi_0(Z(\hat M)^{\Gamma,0}\cap Z(\hat G)^{\Gamma})\to\pi_0(Z(\hat M)^{\Gamma})\to\pi_0(Z(\hat G)^{\Gamma})\to1 .
$$

Its last two terms should be exchanged. Since $Z(\hat M)^{\Gamma}=Z(\hat M)^{\Gamma,0}Z(\hat G)^{\Gamma}$ for a Levi subgroup, the sequence that holds is

$$
1\to\pi_0(Z(\hat M)^{\Gamma,0}\cap Z(\hat G)^{\Gamma})\to\pi_0(Z(\hat G)^{\Gamma})\to\pi_0(Z(\hat M)^{\Gamma})\to1 .
$$

MW's next equality, quoted above, is the one this corrected sequence gives. The printed order would give its inverse.

Two examples illustrate the identity, with trivial $\Gamma$ and $M=T$ the diagonal torus.

* For $G=GL_2$, take $G_\flat=\mathbb G_m\times SL_2$. All component groups are trivial, and $c$ maps $\mathcal A^{G_\flat}_{T_\flat,\mathbb Z}$ onto $\mathcal A^{G}_{T,\mathbb Z}=\mathbb Z(1,-1)$, so the index is $1$.
* For $G=PGL_2$, take $G_\flat=SL_2$. Then $\pi_0(Z(\hat G))=\mu_2$ and the other three component groups are trivial. The coroot lattice has index $2$ in the coweight lattice $\mathcal A^G_{T,\mathbb Z}$.

## Source

* C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.4.1 (pp. 795–796) and VII.4.4 (7)–(11) with the diagrams on pp. 804–806. `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
