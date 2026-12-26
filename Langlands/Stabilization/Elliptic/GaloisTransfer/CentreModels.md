# Centre models from dual torus embeddings

Let $F$ be a number field, $K=\bar F$ and $\Gamma=\operatorname{Gal}(K/F)$. For a
maximal torus $T$ of a connected reductive group (a `Choice` `a`), write
$X=X_*(T_K)$ (`a.lattice K`), $X_{sc}=X_*(T_{sc,K})$ and
$\pi=X/X_{sc}$ (`a.atChoice K`) with its Galois action `centreAction a`. The
relative Tamagawa factor at the torus is `groupTau a = tauOne (centreAction a) _`.

This module builds [centre models](../../Coefficient/Global.md) of the centres
$Z(\hat G)$ and $Z(\hat H)$ out of dual torus embeddings, and identifies the
factors `C.tau` of the coefficient coordinates `ExtensionDatum.Coordinates` of an
elliptic triple with `groupTau`. This is the comparison of Kottwitz (1986), §9.4,
of the centres with the character groups of the fundamental groups: the
character group of $Z(\hat G)$ is $\pi$ with its Galois action.

## Main results

- `dualCentreModel`: let $j:\operatorname{Hom}(X,\mathbb C^\times)\to\mathrm{GL}_n(\mathbb C)$
  be an injective homomorphism that is diagonal in some basis, with weights
  $w_i\in X$, i.e. $q\,j(z)\,q^{-1}=\operatorname{diag}(z(w_i))$. Let
  $Z\le\mathrm{GL}_n(\mathbb C)$ consist exactly of the $j(z)$ with $z$ trivial on
  $X_{sc}$ (`toScDual a z = 1`), and let $B\le\mathrm{GL}_n(\mathbb C)\times\Gamma$
  act on these points through the Galois action on $X$:
  $b_1 j(z) b_1^{-1}=j(z\circ\sigma^{-1})$ for $\sigma=b_2$. Then $Z$ has a
  centre model with character module $\pi$ and action `centreAction a`;
  `dualCentreModel_tau` says that its factor is `groupTau a` by definition.
- `mem_center_iff`: in a dual model `M : DualModel F G L` of a connected reductive
  $G$, the centre `center L` consists exactly of the points `M.embed a z` with
  `toScDual a z = 1`. One direction is `dualModelCentre`; for the other, a central
  element commutes with the dual torus, hence lies in it by the fourth clause of
  `IsDualEmbedding`.
- `ambientCentreModel` and `tau_eq_groupTau_of_dualModel`: every centre model of
  `center L` over `L.group` has the factor `groupTau a`, for each maximal torus `a`
  of `G`.
- `tripleCentreModel` and `tripleTau_eq_groupTau`: for an elliptic triple `A` and a
  maximal torus `b` of `A.H`, every centre model of `A.D.centre` over `A.D.group`
  has the factor `groupTau b`.
- `Elliptic.tauOne_centreAction_pos` gives `0 < groupTau a`.
- `triple_coefficient`: given a dual model of some connected reductive $G$ with
  L-group `L` and a maximal torus `a` of $G$, every elliptic triple `A` has
  coordinates, and for all coordinates `C` and all maximal tori `b` of `A.H`,
  `C.G.tau = groupTau a`, `C.H.tau = groupTau b`, both are positive, and
  `A.D.value C = groupTau a * (groupTau b)⁻¹ * (Nat.card A.D.Out)⁻¹`.

## Proofs

**Evaluation coordinates.** A character $\kappa$ of $\pi$ gives the dual torus
point $\kappa\circ\mathrm{pr}$ (`liftChar`), trivial on $X_{sc}$. Conversely a
point $z$ trivial on $X_{sc}$ factors through the quotient (`exists_liftChar`,
via `Submodule.liftQ`), and `liftChar` is injective because $\mathrm{pr}$ is
surjective. Composing with $j$ gives a bijective homomorphism `centreOfChar`
onto $Z$; `centreEval` is its inverse, and `centreEval_projection` computes
$\mathrm{eval}(x)(\mathrm{pr}\,\nu)=z(\nu)$ when $x=j(z)$.

**The weights span.** `span_eq_top`: the weights $w_i$ span $X$ over $\mathbb Z$.
Otherwise some $\nu$ has nonzero image in $X/S$, $S=\operatorname{span}(w_i)$,
and `CharacterModule.exists_character_apply_ne_zero_of_ne_zero` gives a
character $c:X/S\to\mathbb Q/\mathbb Z$ with $c(\bar\nu)\ne0$. Composing with the
injective character `circleChar` $:\mathbb Q/\mathbb Z\to\mathbb C^\times$,
$q\mapsto e^{2\pi i q}$ (injective by `Circle.exp_eq_one`), gives a dual torus
point $z$ that is $1$ on every $w_i$. Then $q\,j(z)\,q^{-1}=1$, so $z=1$ by
injectivity of $j$, contradicting $z(\nu)\ne1$.

**Topology.** The cocharacters $\nu$ for which $z\mapsto z(\nu)$ is the restriction
of a continuous function of the matrix $j(z)$ form an additive subgroup
(`coordinateSubgroup`: products for sums, composition with matrix inversion for
negatives). It contains each $w_i$, through the diagonal entry
$(q\,x\,q^{-1})_{ii}$, hence is everything. Applied to $\nu$ and $-\nu$, this
makes each coordinate $x\mapsto\mathrm{eval}(x)(\mathrm{pr}\,\nu)$ continuous
into $\mathbb C^\times$ (`Units.continuous_iff`). Conversely
$\varphi\mapsto q^{-1}\operatorname{diag}(\varphi(\mathrm{pr}\,w_i))\,q$ is
continuous (`diagUnit`, `continuous_diagUnit`), and composed with the coordinates
it is the inclusion of $Z$. Hence the coordinates are inducing
(`Topology.IsInducing.of_comp`), which is `isInducing_centreEval`.

**Action.** For $b\in B$ and $x=j(z)\in Z$ the point
$z_1=z\circ\sigma^{-1}$, $\sigma=b_2$, is again trivial on $X_{sc}$ because the
coroot map is Galois equivariant (`corootMap_galois`), and
$j(z_1)=b_1xb_1^{-1}$ by hypothesis. Its coordinates satisfy
$\mathrm{eval}(j(z_1))(\sigma\,\mathrm{pr}\,\nu)=z(\sigma^{-1}\sigma\nu)
=\mathrm{eval}(x)(\mathrm{pr}\,\nu)$, which is the `action` field.

**Lifts.** `conj_eq_of_lift` reduces the hypothesis on all of $B$ to one lift
$g$ over each $\sigma$ acting as $\sigma$ on the whole dual torus: another element
$b$ over $\sigma$ is $g h$ with $h$ in a subgroup $D$ commuting with the points of
$Z$, so $b_1 j(z) b_1^{-1}=g\,j(z)\,g^{-1}$. For the ambient model the lifts are
the last clause of `IsDualEmbedding`, $D$ is the dual group `L.dual`
(`inv_mul_mem_dual_of_mem`) and the points of $Z$ are central. For the triple the
lifts are `GaloisEllipticTriple.exists_lift_embed`, $D$ is `A.D.dual`
(`ExtensionDatum.inv_mul_mem_dual`), and `A.D.centre` is the centre of the L-group
`A.galoisL` of `A.H` (`tripleCentre_eq`, from `A.dual_eq`), so `mem_center_iff`
for the dual model `A.model` describes it; `A.H` is connected reductive because it
is quasi-split.

**Factors and positivity.** Every element of $\Gamma$ lifts to `L.group` (last
clause of `IsDualEmbedding`) and to `A.D.group` (`A.D.onto`), so
`CentreModel.tau_eq` in [`CentreModelTau`](../../Coefficient/CentreModelTau.md)
identifies the factor of any centre model with that of the models above.
`Elliptic.tauOne_centreAction_pos` gives positivity by finite generation of $\pi$
(`atChoice_finite`).
For `triple_coefficient`, coordinates exist by choosing a maximal torus of the
quasi-split group `A.H` (`nonempty_choice`), and the value formula follows by
unfolding `ExtensionDatum.value`.
