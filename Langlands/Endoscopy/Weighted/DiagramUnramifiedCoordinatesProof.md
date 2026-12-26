# Proof of the cocharacter comparison for unramified diagrams

The module `Langlands.Endoscopy.Weighted.DiagramUnramifiedCoordinatesProof`
proves the comparison of
[`DiagramUnramifiedCoordinatesStatement`](DiagramUnramifiedCoordinates.md),
which follows J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §5.3 p. 151, and the conjugations of *L’endoscopie tordue n’est pas
si tordue*, §3.2 and §5.9(ii).

The theorem is

```
theorem diagramUnramifiedCoordinates :
    DiagramUnramifiedCoordinatesStatement.{v}
```

It is the conditional theorem

```
DiagramUnramifiedCoordinatesProof.comparison_of
  (hq : DiagramGeometricQuotientStatement.{0})
  (hf : DiagramFixedIsogenyStatement.{0})
  (Q : DiagramUnramified O ε) (C : DiagramReferenceCoordinates D A A') :
  Nonempty (C.Comparison Q)
```

applied to `diagramGeometricQuotient.{0}`
([`DiagramGeometricQuotientProof`](DiagramGeometricQuotientProof.md)) and
`diagramFixedIsogeny.{0}`
([`DiagramFixedIsogenyProof`](DiagramFixedIsogenyProof.md)). The two
hypotheses of `comparison_of` are the integral geometric quotient
([`DiagramGeometricQuotient`](DiagramGeometricQuotient.md)) and the
fixed-to-quotient isogeny with its norm inverse
([`DiagramFixedIsogeny`](DiagramFixedIsogeny.md)), both at the universe of
the ground field, which is `Type`. The universe `v` of the twisted space $X$
plays no role in the argument. The lattice calculation `diagramTorus`
([`DiagramTorusProof`](DiagramTorusProof.md)) is also used.

Throughout, $K$ is the separable closure of $F$. A subscript $K$ denotes
base change to $K$ (`GroupScheme.baseChange` and
`CommGroupScheme.baseChange` along `algebraBaseMap F K`). For a morphism $q$
of base-changed tori, $q_*$ is `diagramPush q`, postcomposition on
cocharacters. Composites of morphisms are written in diagrammatic order,
like `≫`: $q\,q'$ means first $q$, then $q'$.

## Pushforward on cocharacters

`diagramPush q` sends $\nu$ to $\nu\circ q$. Its underlying morphism of group
schemes is `groupHom ν ≫ q` by definition (`groupHom_push`). The lemmas
used below are:

* functoriality: $(q\,q')_* = q'_*\,q_*$ and $\mathrm{id}_*=\mathrm{id}$
  (`push_comp`, `push_id`);
* $q_*$ is injective when $q$ is a monomorphism over the base
  (`push_injective`, from `FixedLeviCentralizerProof.cancel_mono_hom`);
* $q_*$ is bijective when $q$ has a two-sided inverse
  (`push_bijective_of_inverse`), in particular for an isomorphism $c$ of
  commutative group schemes (`push_bijective`);
* a composite of morphisms with injective pushforwards has injective
  pushforward (`push_comp_injective`);
* $(n\cdot 1)_{K,*}y = n\,y$ (`push_nsmul`). The base change of $n\cdot 1$ is
  $n\cdot 1$ by `TorusSurjectionIsogenySection.baseChange_map_zsmul_id`, and
  postcomposition with $n\cdot 1$ is multiplication by $n$
  (`Preadditive.comp_nsmul`).

## Periods and monomorphisms

`pow_restrict` shows by induction on $m$ that $t\,\theta = \alpha\,t$ implies
$t\,\theta^m=\alpha^m\,t$. Multiplication in `Aut` is composition in the
reverse order (`Aut.mul_asIso`). If $t$ is a monomorphism and $\theta^n=1$,
then $\alpha^n\,t=t$, so $\alpha^n=1$ (`pow_eq_one_of_restrict`).

`mono_of_isConnectedFixed`: the inclusion of a neutral fixed component is a
monomorphism. Indeed it factors as an open immersion followed by the
representing monomorphism of the fixed subgroup functor.

## Lattice lemmas

These lemmas take the maps of base-changed tori as variables. Let $e$ be a
$\mathbb Z$-linear identification of a lattice $Y$ with the cocharacters of
$T_K$, and let $\tau$ be a map on $Y$ with $e\tau=\alpha_{K,*}e$.

* `fixed_image`. Let $c\colon S_K\to T_K$ have inverse $c'$, with
  $\beta_K c=c\,\alpha_K$, and let $w_K\beta_K=w_K$. Assume every
  $\beta_K$-fixed cocharacter of $S_K$ lies in the image of $w_{K,*}$. Then the
  image of $e^{-1}(w_K c)_*$ is the set of $\tau$-fixed vectors. One
  direction uses $w_K c\,\alpha_K = w_K\beta_K c = w_K c$. For the other,
  $c'\beta_K=\alpha_K c'$, so $c'_*$ carries $\alpha_{K,*}$-fixed cocharacters
  to $\beta_{K,*}$-fixed ones.
* `square_aux`. If $q_K = c\,\xi\,d^{-1}$, then
  $\xi_*(w_K c)_* = d_*(w_K q_K)_*$.
* `twist_pow`, `twist_pow_eq_one`. Then $e\tau^m=(\alpha^m)_{K,*}e$, hence
  $\tau^n=1$ when $\alpha^n=1$.
* `quotient_of`. Let $\xi_*$ be surjective with kernel
  $\{x : \exists m>0,\exists y,\ m x = y-\alpha_{K,*}y\}$. Then the same holds
  for $e'^{-1}\xi_* e$, with $\tau$ in place of $\alpha_{K,*}$.
* `push_square_nsmul`. If $r_K\,(wq)_K=(n\cdot1)_K$, then
  $(wq)_{K,*}r_{K,*}y=n\,y$.

## The comparison

Write $\theta$ for `D.θ`, $t,s$ for the inclusions of $T=$`D.T` and
$S=$`Q.pair.S` in $G$, and $\alpha$, $\beta$ for their restricted
automorphisms. The remaining data are $w\colon W\to S$, $q\colon S\to B$,
$c$, $d$ and $\xi$ of the diagram.

1. **Period.** `O.tame` gives $n>0$ prime to the residue characteristic with
   $\theta^n=1$. The maps $t$ and $s$ are closed subgroups, hence
   monomorphisms (`IsClosedSubgroup.mono_overHom`). The relations
   `D.restrict` and `Q.pair.restrict` then give $\alpha^n=1$ and $\beta^n=1$.
   The latter is the field `period`, and coprimality is the field `tame`.
2. **Norm inverse.** The tori $S$, $B$, $W$ are connected reductive, so their
   structure morphisms are affine
   (`isConnectedReductive_of_fieldSplitting`). Then `hf` applied to
   $S,B,W,\beta,n,w,q$, `Q.torus.fixed` and `Q.pair.quotient` gives the field
   `R`.
3. **Fixed lattice.** `IsConnectedFixed.baseChange` gives the neutral fixed
   property of $w_K$ for $\beta_K$. Hence $w_K$ is a monomorphism and
   $w_K\beta_K=w_K$ (`comp_hom_eq_of_isConnectedFixed`). Every
   $\beta_K$-fixed cocharacter factors through $w_K$
   (`exists_lift_of_isConnectedFixed`, using that $\mathbb G_m$ is
   connected). Injectivity of `fixed` follows from `push_injective`,
   `push_bijective` and bijectivity of `C.source`. The field `image` is
   `fixed_image` with `Q.intertwine` and `C.action`.
4. **Endoscopic map.** `endoscopic` is `C.target.symm` after $d_*$, a
   composite of bijections.
5. **Square.** `square_aux` with `Q.pair.compare` and $d^{-1}d=1$.
6. **Quotient.** Apply `hq` to $T$, $U$, $\alpha$, $n$, $\xi$ and
   `D.quotient`. This gives surjectivity of $\xi_*$ and its kernel, which
   `quotient_of` transports through `C.source`, `C.target` and `C.action`.
   `twist_pow_eq_one` gives the period of `diagramTwist C.θ`. Together these
   are `DiagramTorusQuotient`.
7. **Normalization.** Let $k$ be a field of characteristic zero, so $n$ is a
   unit in $k$. `diagramTorus` gives a section $j$ satisfying
   `IsDiagramInverse`. It also gives $j(p_k(v))=v$ for every fixed vector
   $v$ of the twist on $k\otimes A.Y$. Put $x=i(r_{K,*}y)$, which is fixed by
   step 3. By the square and `push_square_nsmul` with `R.right`,
   $p(x)=e((wq)_{K,*}r_{K,*}y)=n\,e(y)$. Therefore
   $$
   n\,j(1\otimes e(y)) = j(1\otimes n\,e(y)) = j(p_k(1\otimes x)) = 1\otimes x .
   $$
