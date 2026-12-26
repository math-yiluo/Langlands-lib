# Character coordinates on the centre of the dual group: proof

`Langlands.Endoscopy.Global.centreCoordinates` proves `CentreCoordinatesStatement`
(module `Langlands.Endoscopy.Global.Coefficient`): for a connected reductive group $G$ over a
number field $F$ and a dual model `dm : DualModel F G L`
(`Langlands.Stabilization.Elliptic.DualModel`), the centre $Z(\widehat G)$ =
`Langlands.Endoscopy.Data.center L` of the matrix dual group has character coordinates
`CentreCoordinates hG dm`. The coordinates are the definition
`CentreCoordinates.ofDualModel hG dm`. This is the identification of the character group of
$Z(\widehat G)$ with $\pi_1(G)$ as a Galois module (Kottwitz, *Stable trace formula: cuspidal
tempered terms*, Duke Math. J. 51 (1984), §1; source `kottwitz-1984-cuspidal-tempered-terms`).

The proof below is derived from the clauses of `IsDualEmbedding` for the chosen maximal
torus and from the published criterion `dualModelCentre : DualModelCentreStatement`
(module `Langlands.Stabilization.Elliptic.DualModelCentreProof`). That criterion states that
$j_T(t)$ is central exactly when $t$ is trivial on the cocharacters of the simply connected
preimage torus $T_{\rm sc}$, that is, on the image `corootImage` of
$X_*(T_{\rm sc})\to X_*(T)$.

## Notation

Write $a$ = `chosenChoice F G hG` for the chosen maximal torus $T$ and derived cover, $Y=X_*(T_{\bar F})$
= `a.lattice K`, $\pi:Y\to\pi_1(G)=Y/\operatorname{im}X_*(T_{\rm sc})$ for
`a.projection K` and $j$ = `dm.embed a` for the dual torus embedding of
$\operatorname{Hom}(Y,\mathbb C^\times)$ into $\mathrm{GL}_n(\mathbb C)$.

## The isomorphism

- `CentreCoordinates.pullback` is the homomorphism $\chi\mapsto\chi\circ\pi$ from characters
  of $\pi_1(G)$ to characters of $Y$. By `toScDual_pullback` the pullback is trivial on the
  coroot image.
- `CentreCoordinates.ofCharacter` sends $\chi$ to $j(\chi\circ\pi)$. This element is central by
  `dualModelCentre`.
- `ofCharacter_injective`: $j$ is injective (the first clause of `IsDualEmbedding`) and $\pi$
  is surjective.
- `ofCharacter_surjective`: a central $z$ equals $j(t)$ for some $t$ (`center_le_range_embed`).
  By `dualModelCentre`, $t$ is trivial on the coroot image. Hence it descends to a character
  $\chi$ of $\pi_1(G)$ (`Submodule.liftQ`), and $j(\chi\circ\pi)=z$.
- `CentreCoordinates.centreEval` is the inverse isomorphism. If $z=j(t)$, then
  `centreEval_apply` gives $\mathrm{eval}(z)(\pi\nu)=t(\nu)$, because $j$ is injective. This is
  the field `compatible`.

## The topology

By the third clause of `IsDualEmbedding` there are $p\in\mathrm{GL}_n(\mathbb C)$ and weights
$w_1,\dots,w_n\in Y$ with $p\,j(t)\,p^{-1}=\operatorname{diag}(t(w_1),\dots,t(w_n))$.

1. *The weights span $Y$.* `span_eq_top_of_characters` proves that a family $w$ spans an
   abelian group $Y$ if every character $Y\to\mathbb C^\times$ that is trivial on $w$ is
   trivial. Suppose $y$ is not in the span $N$. Mathlib's
   `CharacterModule.exists_character_apply_ne_zero_of_ne_zero` gives a homomorphism
   $c:Y/N\to\mathbb Q/\mathbb Z$ with $c(y+N)\ne0$. Composing with the injective character
   `circleExp` $:r\mapsto e^{2\pi i r}$ of $\mathbb Q/\mathbb Z$ (`circleExp_injective`, from
   `Complex.exp_eq_one_iff`) gives a character trivial on $w$ and nontrivial at $y$. A
   character $t$ trivial on all $w_i$ has $p\,j(t)\,p^{-1}=1$. So $j(t)=1$, and $t=1$ by
   injectivity. Hence the weights span $Y$.
2. *Continuity.* By `centreEval_weight`, the coordinate of $z$ at $\pi(w_i)$ is the diagonal
   entry $(p\,z\,p^{-1})_{ii}$. `continuous_centreEval_weight` proves that this coordinate is
   continuous as a map to $\mathbb C^\times$ (`Units.continuous_iff`); its inverse is the
   entry of $p\,z^{-1}p^{-1}$. Since the weights span $Y$, induction on the span
   (`continuous_centreEval`) makes every coordinate $z\mapsto\mathrm{eval}(z)(\pi\nu)$
   continuous. So the map $z\mapsto(m\mapsto\mathrm{eval}(z)(m))$ to
   $\pi_1(G)\to\mathbb C^\times$ with the product topology is continuous.
3. *Inducing.* The map $g(\varphi)=p^{-1}\operatorname{diag}(\varphi(\pi w_i))\,p$ from
   $\pi_1(G)\to\mathbb C^\times$ to $\mathrm{GL}_n(\mathbb C)$ is built with `diagUnit` and is
   continuous (`continuous_diagUnit`). The map $g$ composed with the coordinates is the
   inclusion of $Z(\widehat G)$, which is inducing. Hence the coordinates are inducing
   (`Topology.IsInducing.of_comp`, in `isInducing_centreEval`).

## The Galois action

`centreEval_action` proves the field `action`. Let $(g,\sigma)$ be in the L-group and let
$z$ be central. The dual group is the fibre of the L-group over $1$. So conjugation by $g$
and by $g^{-1}$ preserves it, and $y=gzg^{-1}$ is again central. The last clause of
`IsDualEmbedding` gives a lift $(g_0,\sigma)$ with
$g_0\,j(t)\,g_0^{-1}=j(t\circ\sigma^{-1})$, where $\sigma^{-1}$ acts by
`torusAction a σ⁻¹`. The element $g_0^{-1}g$ lies in the dual group and commutes with $z=j(t)$.
Therefore $y=g_0zg_0^{-1}=j(t\circ\sigma^{-1})$. The Galois action on $\pi_1(G)$ is
descended from the action on $Y$, so $\sigma(\pi\nu)=\pi(\sigma\nu)$ holds by definition (this
is `galoisRepresentation_projection`). By
`centreEval_apply` and `Representation.inv_self_apply`,
$$\mathrm{eval}(y)(\sigma\,\pi\nu)=t(\sigma^{-1}\sigma\nu)=t(\nu)=\mathrm{eval}(z)(\pi\nu).$$

The proof uses only the chosen maximal torus. It does not use the comparison clause
`DualModel.compare`.
