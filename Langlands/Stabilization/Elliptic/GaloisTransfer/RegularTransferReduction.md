# Kottwitz §6.10(b) from rational transfer and descent

This module proves `RegularTransferReductionStatement` of `Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransfer`. The statement says that `RationalTransferExistenceStatement` and `StrongRepresentativeDescentStatement` together imply `RegularTransferStatement`, the assignment of Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), p. 384. Here $\bar F$ is `AlgebraicClosure F`, $j_T$ is `DualModel.embed` for a `Choice` with torus $T$, and $s$ is the element `ExtensionDatum.s` of the datum of the elliptic triple, a `GaloisEllipticTriple`.

The proof has an existence half, proved in this module, and a uniqueness half, the theorem `regularPairUniqueness` of `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferUnique`, which proves `RegularPairUniquenessStatement`. The final theorem `regularTransferReduction` takes the two hypotheses, obtains a pair from `exists_comesFrom`, and gets uniqueness from `regularPairUniqueness`.

## The image of $s$ in the dual torus

`GaloisEllipticTriple.sDual` and `GaloisEllipticTriple.cDual` are $s$ and the central cocycle $c$ of the datum, read as matrices of the ambient dual group. `GaloisEllipticTriple.s_mem_dual` shows $s\in\hat G$, which is `ExtensionDatum.s_mem`. `GaloisEllipticTriple.s_comm_of_mem` shows that $s$ commutes with $\hat H = \mathcal H\cap\hat G$, since `ExtensionDatum.dual_eq` puts $\hat H$ inside the centralizer of $s$. The dual tori of $H$ lie in $\hat H$ by `GaloisEllipticTriple.embed_mem_dual`.

`exists_embed_conj_s` takes $x$ with `AdmissibleVia` for an isomorphism $T_H\to T$ over $\bar F$, so that $x\,j_{T_H}(\cdot)\,x^{-1}$ is $j_T$ composed with the dual of the isomorphism. Then $x s x^{-1}$ lies in $\hat G$ and commutes with $j_T(\hat T)$, because $s$ commutes with $j_{T_H}(\hat T_H)\subseteq\hat H$. The axiom $\hat G\cap Z(j_T(\hat T))=j_T(\hat T)$ of `IsDualEmbedding` gives $u\in\hat T$ with $x s x^{-1}=j_T(u)$.

## Galois equivariance

The [Galois action and centrality lemmas](../RegularTransferReduction.md) work independently of the endoscopic triple. `cocharacter_galois_comp` says that the Galois action on cocharacters over $\bar F$ commutes with composition by a morphism of tori defined over $F$. Its proof is that of `Choice.corootMap_galois`, by `transportCocharacter_naturality`. Consequently `dualPullback_galois` shows that the dual pullback along the base change of a morphism over $F$ is Galois equivariant. The pullback along a composite is `dualPullback_comp` of `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferUnique`.

## The element $\kappa$

Let $f:T_H\to T$ be an isomorphism over $F$, $x$ admissible for its base change, and $x s x^{-1}=j_T(u)$. The element $\kappa$ is the restriction `toScDual` of $u$ to the cocharacters of the simply connected torus $T_{\mathrm{sc}}$.

`toScDual_eq_one_of_central` shows that a point $\zeta\in\hat T$ with $j_T(\zeta)$ central in $\hat G$ is trivial on $X_*(T_{\mathrm{sc}})$. Let $\alpha^\vee$ be a coroot. By `IsDualEmbedding`, it is the weight of a root subgroup $U$ of $\hat G$, so $j_T(\zeta)U(r)j_T(\zeta)^{-1}=U(\zeta(\alpha^\vee)r)$. Centrality and injectivity of $U$ give $\zeta(\alpha^\vee)=1$. The image of $X_*(T_{\mathrm{sc}})\to X_*(T)$ is the coroot span (`Choice.corootImage_eq_corootSpan`, for connected reductive $G$, which quasi-splitness provides). `center_mem_range` shows that the centre $Z(\hat G)$ lies in $j_T(\hat T)$.

`embed_galois_conj_s` gives, for each $\sigma$ in the Galois group,
$$j_T(u\circ\sigma^{-1}) = c(\sigma)^{-1}\,j_T(u).$$
Take a lift $(g,\sigma)$ of $\sigma$ in ${}^LG$ for $T$ from the last clause of `IsDualEmbedding`, and a lift $(h,\sigma)\in\mathcal H$ for $T_H$ from `GaloisEllipticTriple.exists_lift_embed`. Both are chosen for this $\sigma$ alone; no section over the Galois group is used. By Galois equivariance of the dual pullback, $k=x h x^{-1}$ and $g$ induce the same conjugation on $j_T(\hat T)$. So $g^{-1}k$ lies in $\hat G$ and centralizes $j_T(\hat T)$, and $k=g\,j_T(\mu)$ for some $\mu$. The condition `ExtensionDatum.conj` gives $s h s^{-1}=c(\sigma)h$, hence $h s h^{-1}=c(\sigma)^{-1}s$. Conjugating $j_T(u)=x s x^{-1}$ by $k$ in the two ways gives the displayed formula, since $c(\sigma)$ is central and $\hat T$ is commutative.

`toScDual_mem_fixedDual` deduces that $\kappa$ is Galois fixed: $(u\circ\sigma)u^{-1}$ has central image, so it is trivial on $X_*(T_{\mathrm{sc}})$, and `Choice.corootMap_galois` compares the two Galois actions. `toScDual_mem_liftableAt` treats a decomposition group $\Delta$. Local triviality of $c$ (`IsLocallyTrivialAt`) gives $z_0\in Z(\hat G)$ with $g z_0 g^{-1}=z_0\,c(\sigma)$ for lifts over $\sigma\in\Delta$. Write $z_0=j_T(\zeta_0)$. Then $u\zeta_0$ is fixed by $\Delta$, and it has the same restriction $\kappa$ because $\zeta_0$ is central. `mem_kottwitzGroup` collects the finite and real places: $\kappa$ lies in `kottwitzGroup`.

## Existence

`exists_comesFrom` follows the source. `RationalTransferExistenceStatement`, applied to the representative `StrongClass.rep` of the endoscopic class, gives a strong representative $t'\in T'(F)$, an isomorphism $f:T_H\to T'$ over $F$ and an admissible $x$. Let $t$ be the chosen representative of the stable class of $t'$. `StrongRepresentativeDescentStatement` gives $\varphi:T'\to T$ over $F$ with $\varphi(t')=t$, and a point of $G(\bar F)$ inducing $\varphi$. `DualModel.compare` turns this point into $y\in\hat G$ with $y\,j_T(\cdot)\,y^{-1}=j_{T'}\circ\hat\varphi$. Then $y^{-1}x$ is admissible for $\varphi\circ f$. The previous sections give $u$ and $\kappa\in$ `kottwitzGroup`, and the pair of the stable class with $\kappa$ satisfies `ComesFrom`.
