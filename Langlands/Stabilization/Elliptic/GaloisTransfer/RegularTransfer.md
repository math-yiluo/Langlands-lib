# The pair attached to a regular endoscopic class

`Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferStatement` expresses the assignment used in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §6.10(b), p. 384, and just before Lemma 9.7, p. 396. It concerns the construction of the pair alone. It makes no claim about the product of local transfer factors. The ambient group here is the quasi-split group $G_0$ of §9.3, with simply connected derived subgroup.

The elliptic endoscopic triples are the `GaloisEllipticTriple`s of [GaloisTriple](../GaloisTriple.md), following Kottwitz (1984), §§7.1–7.4. Their extension $\mathcal H\subseteq{}^LG$ projects onto $\Gamma_F$ with a lift of each element chosen separately, and need not have a homomorphic section over $\Gamma_F$. The L-group of $H$ is a separate group in the same matrix group, with the same dual group $\widehat H$ and the same outer action; `A.model` is its dual model. The split triples of [EllipticTriple](../EllipticTriple.md) are the special case where $\mathcal H$ itself is the L-group of $H$; `EllipticTriple.toGalois` maps them to general triples.

The [representatives and pairs](../RegularTransfer.md) are common to split and general triples. A `StrongRepresentative` is a rational point $t$ of a maximal $F$-torus, whose image has that torus as its full scheme-theoretic centralizer. The torus must be elliptic. `StrongClass` takes the image of these representatives in the geometric conjugacy classes, so the rational representatives in one stable class give only one index. `StrongClass.rep` fixes coordinates for that class. A `RegularPair` consists of such a class for $G_0$ and an element of the Kottwitz group of its chosen centralizer.

Let $T_H$ be the centralizer of a representative in an elliptic triple, $T$ a maximal torus of $G_0$, and $f:T_{H,\bar F}\to T_{\bar F}$ an isomorphism. Write $j_H$ and $j$ for the complex dual torus embeddings, including $\widehat H$ into $\widehat G$ in the first case. `AdmissibleVia` requires $x\in\widehat G$ with

$$x j_H(\widehat f(v))x^{-1}=j(v)\qquad(v\in\widehat T).$$

`HasStrongImage` requires such an isomorphism for which the full centralizer of $f(t_H)$ over $\bar F$ is $T_{\bar F}$. This is the restriction on `EndoscopicClasses`. It includes the relative regularity test in this range, since no ambient root vanishes on the image in the sense $\alpha(f(t_H))=1$. Relative regularity alone would allow singular elements even in the identity datum. The geometric test uses neither a rational transfer nor a choice of $\kappa$.

`ComesFrom` requires an admissible **rational** torus isomorphism sending $t_H$ to the chosen representative $t$ of the target class. For the same $x$ it requires

$$xsx^{-1}=j(u),\qquad u|_{X_*(T_1)}=\kappa,$$

where $T_1$ is the preimage torus in the simply connected cover. This restriction is `toScDual` and discards the central ambiguity. The statement asserts existence and uniqueness of the resulting pair for every class in `EndoscopicClasses`. The definition uses the dual embeddings to express admissibility and makes rationality and the lift of $\kappa$ parts of the conclusion.
