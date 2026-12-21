# Endoscopic groups and admissible embeddings of maximal tori

This module sets out the parts of Langlands–Shelstad, *On the definition of transfer
factors* (Math. Ann. 278, 1987), §§1.2–1.3, that the transfer factor needs. These are
the dual group of the endoscopic group $H$, the admissible embeddings $T_H\to T$ of
maximal tori, the image relation between points of $H(F)$ and $G(F)$, and the element
$s_T\in\hat T$. The endoscopic datum is the Library's dual-side
`EndoscopicDatum L a` over a matrix L-group `L : TwistedMatrixLGroup W` (module
`Langlands.Endoscopy.Data.Basic`). Splittings of algebraic groups are
`GaloisPinningData F K G` (module `Langlands.GroupScheme.Reductive.StarAction`). Here
$K/F$ is a field extension and $\Gamma=\operatorname{Aut}_F(K)$. Splittings of dual
groups in matrix models are those of `Langlands.Endoscopy.TransferFactor.ChiEmbedding`
(`IsDualRootHom`, `IsDualSplitting`).

## The definitions in LS §§1.2–1.3

**L-group data (§1.2).** $G$ has L-group data $(\hat G,\varrho,\eta_G)$, and
${}^LG=\hat G\rtimes W_F$. For a split extension $\mathcal H$ of $W_F$ by $\hat H$,
fix a Γ-splitting $\mathrm{spl}=(\mathcal B,\mathcal T,\{X_\alpha\})$ of $\hat H$ and
a section $c$ of $\mathcal H\to W_F$. Each $\operatorname{Int}c(w)$, corrected by an
inner automorphism of $\hat H$, preserves $\mathrm{spl}$. This gives an L-action
$\varrho_{\mathcal H}$ that does not depend on $c$. Endoscopic data
$(H,\mathcal H,s,\xi)$ require that (i) $H$ is quasi-split over $F$ and (ii)
$\varrho_{\mathcal H}=\varrho_H$. They also require (iii) $s\in\hat G$ semisimple and
(iv) $\xi\colon\mathcal H\to{}^LG$ an L-homomorphism with
$\operatorname{Int}s\circ\xi=a\otimes\xi$, where $\xi|_{\hat H}$ is an isomorphism onto
$\operatorname{Cent}(s,\hat G)^0$.

**Point correspondences (§1.3).** Pairs $(\mathcal B_H,\mathcal T_H)$ in $\hat H$ and
$(B_H,T_H)$ in $H$ give $\hat T_H\cong\mathcal T_H$. Choose $x\in\hat G$ with
$\operatorname{Int}x\circ\xi(\mathcal T_H)=\mathcal T$ and
$\operatorname{Int}x\circ\xi(\mathcal B_H)\subset\mathcal B$. With pairs in $\hat G$
and $G$, this gives isomorphisms $\hat T_H\to\mathcal T_H\to\mathcal T\to\hat T$ and
$T_H\to T$. If $T_H$ is defined over $F$ and the choices make $T$ and $T_H\to T$
defined over $F$, then $T_H\to T$ is an *admissible embedding* of $T_H$ in the
quasi-split $G^*$. Let $\gamma_H\in H(F)$ be $G$-regular semisimple, with
$T_H=\operatorname{Cent}(\gamma_H,H)^0$ and an admissible embedding $T_H\to T_{G^*}$.
Let $\gamma_G\in G(F)$ be regular semisimple, with
$T_G=\operatorname{Cent}(\gamma_G,G)^0$. Then $\gamma_H$ is an *image* of $\gamma_G$ if
some $x\in G^*$ has $\operatorname{Int}x\circ\psi$ mapping $\gamma_G$ to the image of
$\gamma_H$ in $T_{G^*}$ and $T_G$ to $T_{G^*}$. The admissible embedding also gives
$\hat T\cong\hat T_H\to\hat H$, and $s_T\in\hat T$ is the element mapped to $s$.

## Definitions

- `PinnedDualTorus d` is $\hat T=\operatorname{Hom}(X_*(\bar T_K),\mathbb C^\times)$ for
  the torus $\bar T$ of the splitting `d`.
- `IsDualGroupData grp d q j x` says that `grp` $\subseteq GL_n(\mathbb C)\times W$ is
  a matrix model of the L-group of $G$ with the $F$-splitting `d`. Here
  $q\colon W\to\Gamma$. The conditions are the following.
  - `d` is an $F$-splitting (`IsRationalSplitting`).
  - $j$ is an isomorphism of $\hat T$ onto a maximal torus $\mathcal T$ of the dual
    group `grp` $\cap(GL_n\times 1)$, and the roots of $\mathcal T$ are exactly the
    coroots of $(G_K,\bar T_K)$. The simple root homomorphisms are the `x i`.
  - Each $w\in W$ has a lift $(g,w)\in$ `grp` whose conjugation action permutes the
    `x i` and acts on $\mathcal T$ as $q(w)$ acts on $\hat T$, by
    $(\sigma t)(y)=t(\sigma^{-1}y)$ (`dualAct`).

  The last condition says $\varrho_{\mathcal H}=\varrho_H$: correcting the action of
  a lift by an inner automorphism to preserve the splitting yields the L-action of
  $H$ on its dual torus.
- `IsLGroupSplitting grp d q j x s₀` adds a homomorphic section $s_0$ of
  `grp` $\to W$ with $(j,x,s_0)$ a Γ-splitting (`IsDualSplitting`), each $s_0(w)$ acting
  on $\mathcal T$ as $q(w)$ acts on $\hat T$. Then `grp` is ${}^LG=\hat G\rtimes W$.
- `IsEndoscopicGroup D dH q jH xH` is `IsDualGroupData D.group dH q jH xH`. It says
  that $H$, with the $F$-splitting `dH`, satisfies conditions (i) and (ii) for
  $\mathcal H$ = `D.group`. The dual group of $H$ is then `D.dual`. Conditions (iii)
  and (iv), with $\xi$ the inclusion of `D.group` in `L.group`, are part of
  `EndoscopicDatum`, which states them in the twisted form of Kottwitz–Shelstad
  (2.1.1)–(2.1.4); the untwisted case is LS's.
- `IsCompatibleDualTori dG dH jG jH ℓ` says that the dual tori of the splittings of
  $\hat H$ and $\hat G$ match. Here
  $\ell\colon X_*(\bar T_{H,K})\to X_*(\bar T_K)$, and the conditions are
  $j_H(t\circ\ell)=j_G(t)$ and that $\ell$ maps positive coroots of $H$ to positive
  coroots of $G$. With $\xi$ the inclusion of matrix models, these are the conditions
  $\operatorname{Int}x\circ\xi(\mathcal T_H)=\mathcal T$ and
  $\operatorname{Int}x\circ\xi(\mathcal B_H)\subset\mathcal B$ above, for $x=1$.
- `IsAdmissibleEmbedding dG dH ℓ i iH f` is defined for the quasi-split group $G$,
  maximal $F$-tori $i\colon T\to G$, $i_H\colon T_H\to H$ and an $F$-homomorphism
  $f\colon T_H\to T$. It says that there are $h\in G(K)$, $h_H\in H(K)$ and
  isomorphisms $e\colon\bar T_K\cong T_K$, $e_H\colon\bar T_{H,K}\cong T_{H,K}$
  conjugating the tori of the splittings onto $T$, $T_H$ (`IsConjugatingIso`) such
  that $f\circ e_H=e\circ\ell$ on cocharacters. The choice of $(h,e)$ is the choice
  of the Borel subgroup $h\bar Bh^{-1}\supset T$. So $f$ is admissible exactly when it
  is the isomorphism $T_H\to T$ of LS for some choice of Borel subgroups.
- `IsAdmissibleEmbeddingTwist dG dH ℓ ψ i iH f` is the version for a maximal
  $F$-torus $i\colon T\to G'$ of an inner form $G'$, where $\psi\colon G'(K)\cong G(K)$
  is the map on $K$-points of an inner twist. It asks for an admissible embedding
  $f_0\colon T_H\to T_0$ into a maximal $F$-torus $i_0\colon T_0\to G$, an
  $F$-isomorphism $g\colon T\to T_0$ and $x\in G(K)$ with $g\circ f=f_0$ and
  $i_0\circ g=\operatorname{Int}x\circ\psi\circ i$ on $K$-points.
- `IsImage dG dH ℓ ψ γH γG` says that there are a maximal $F$-torus
  $i_H\colon T_H\to H$ with $\gamma_H=i_H(\delta_H)$, an admissible embedding
  $f_0\colon T_H\to T_0$ into a maximal $F$-torus of $G$, and $x\in G(K)$ with
  $x\,\psi(\gamma_G)\,x^{-1}=f_0(\delta_H)$.
- `cocharacterTransport dH eH f` is the map
  $X_*(\bar T_{H,K})\to X_*(T_K)$, $y\mapsto f\circ e_H\circ y$.
- `IsAdmissibleDualEmbedding dH jH eH f e` says that the embedding
  `e : DualTorusEmbedding D (X_*(T_K))` of $\hat T$ in `D.dual` is
  $t\mapsto j_H(t\circ(f\circ e_H)_*)$. This is the composite
  $\hat T\cong\hat T_H\to\hat H$ of LS §1.3. Its element `e.sT` (module
  `Langlands.Endoscopy.Data.TorusElement`) is then $s_T$.

## Theorem

`apply_eq_one_of_isDualRootHom` takes an embedding $j$ of a torus
$\operatorname{Hom}(Y,\mathbb C^\times)$ with $j(s_T)=s$, and a nontrivial root
homomorphism of $j$ in $\mathcal H$ = `D.group` for $y\in Y$. It concludes
$s_T(y)=1$. The proof: $u(c)$ lies in `D.dual`, so it commutes with $s$, and hence
$u(s_T(y)c)=u(c)$ for all $c$. If $s_T(y)\neq1$ this forces $u=1$. So every root of
$H$, viewed as a coroot of $G$ through the admissible embedding, is killed by $s_T$.
This is one half of LS's description of the roots of $H$ as the roots $\alpha$ of $G$
with $\alpha^\vee(s_T)=1$.

## Scope and what is not proved here

- The converse of `apply_eq_one_of_isDualRootHom` (every coroot $\alpha^\vee$ of $G$
  with $\alpha^\vee(s_T)=1$ is a coroot of $H$) is not proved here.
- `IsImage` does not require $T_H=\operatorname{Cent}(\gamma_H,H)^0$, and it does not
  require that $\operatorname{Int}x\circ\psi$ map $\operatorname{Cent}(\gamma_G,G')^0$
  onto $T_0$. For $G$-regular $\gamma_H$ and regular $\gamma_G$ both follow:
  $T_H$ is then $\operatorname{Cent}(\gamma_H,H)^0$, the image $f_0(\delta_H)$ is
  regular, and $T_0=\operatorname{Cent}(f_0(\delta_H),G)^0$. So in that case
  `IsImage` is LS's relation. No regularity is imposed by the definition itself.
- `IsAdmissibleEmbeddingTwist` asks for the restriction of
  $\operatorname{Int}x\circ\psi$ to $T$ to be an $F$-isomorphism $g$ onto $T_0$. In
  LS this is a consequence of the choices, not a separate condition.
- $\psi$ enters only as a group isomorphism $G'(K)\cong G(K)$. That it comes from an
  inner twist (that $\psi^{-1}\sigma(\psi)$ is inner for $\sigma\in\Gamma$) is not
  imposed.
- The characteristic of $F$ and the extension $K/F$ are not restricted by these
  definitions. LS take $K=\bar F$ and $F$ of characteristic $0$.
- The facts that admissible embeddings exist and are unique up to
  $A(T_{G^*})$-conjugacy (LS §1.3) are not proved here. Neither is the independence
  of the image relation from the admissible embedding.
