# Centralizers in the complete families: proof

`Langlands.Endoscopy.Weighted.rootFamilyCentralizers` proves
[`RootFamilyCentralizersStatement`](RootFamilyCentralizers.md) for all based data
`D`, `K`, `B`, every finite group `Γ` and every real inner product space `E`. The
statement concerns the two Levi operations of J.-L. Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §6.3, pp. 160–163, (5)–(8)
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). The proof uses
three Library theorems.

* `diagramLeviTransfer` ([DiagramLeviTransferProof](DiagramLeviTransferProof.md)).
  Its first assertion says that for matched roots $i$, $m(i)$ of a diagram
  root table and any real direction $r$,
  $r(e_1(\alpha_i^\vee))=0$ if and only if $r(\pi f e_2(\beta_{m(i)}^\vee))=0$.
* `torusLeviChart` ([TorusLeviChartProof](TorusLeviChartProof.md)). Its second
  assertion says that for a Levi chart of $M$ in $H$ and a set $\Phi$ of characters
  mapping onto the coroots of $H$, the fixed centre of $H$ is the fixed centre of $M$
  intersected with the annihilator of $\langle\Phi\rangle$.
* `nonstandardCentralizers`
  ([NonstandardCentralizersProof](NonstandardCentralizersProof.md)). Its second
  assertion turns a `NonstandardCentralizers` structure into `LeviCentralizerSpaces`
  whose root set at each lift is the image of all second coroots.

Write $a$ for `S.a`, $r$ for `S.r`, $\mathfrak a_R$ for `S.aR`, and for a barred Levi
$L$ write $\mathfrak a_L$ for `L.space`. Fix the family `F` and its geometry `g`. At a
lift $q$, write $\alpha_i^\vee$ and $\beta_k^\vee$ for the coroots of the first and
second systems of the diagram `S.diagram q`, $e_1$, $e_2$, $\pi$, $f$ for its torus maps
and $m$ for `matchRoot`, and $b^\vee$ for the coroots of `B`.

## Relative Levis

A relative Levi `L : RelativeLeviRoots D a b R` is a root set of the form
$\{i : a(x)(b_i)=0 \text{ for all } x\in U\}$ for some $U\le R$, and its space is
the part of $R$ on which all $b_i$ with $i\in L$ vanish. The module proves three
facts directly from these definitions.

* `RelativeLeviRoots.space_le`: the space lies in $R$.
* `RelativeLeviRoots.roots_eq_zeroRoots`: $L$ is the set of roots vanishing on its
  space. Every root of $L$ vanishes on the space by definition. Conversely $U$ is
  contained in the space, since $U\le R$ and every root of $L$ vanishes on $U$; so a
  root vanishing on the space vanishes on $U$ and lies in $L$.
* `RelativeLeviRoots.space_injective`: two relative Levis with the same space have
  the same roots by the previous fact, hence are equal.

## The coordinate identity

`EllipticRootBase.a_apply_eq`: for $x\in\mathfrak a_R$, any lift $q$ and
$y\in Y_B$,
$$
a(x)(y)=h(x)(f y)=r(x)\bigl(\pi f y\bigr).
$$
The first equality is the definition of $a$, the second is `S.coordinates`, and
`S.quotient` and `S.projection` identify $\pi$ and $f$ with the maps of the diagram at
$q$.

## Matched roots (second assertion)

`EllipticRootFamily.matchRoot_forward`. The forward epsilon Levi
`S.forward q L` is by definition the set of first roots $i$ with
$r(x)(e_1(\alpha_i^\vee))=0$ for all $x\in\mathfrak a_L\cap\mathfrak a_R$, and
$\mathfrak a_L\le\mathfrak a_R$. Since `matchRoot` is a bijection, the image of this
set is the set of $k$ whose preimage $i=m^{-1}(k)$ lies in it. For
$x\in\mathfrak a_L$, `diagramLeviTransfer` with $r=r(x)$ and the coordinate identity
give $r(x)(e_1(\alpha_i^\vee))=0$ if and only if $a(x)(e_2(\beta_k^\vee))=0$. The latter
condition for all $x\in\mathfrak a_L$ defines the retained roots `kept L`.

## Projected roots (first assertion)

`EllipticRootFamily.projectedRoots`. Choose $z$ in the fixed Levi centre with
$q=s z$, as `q.property` provides. Put $\tau$ = `dualProjection (S.i.comp S.j)`; the
field `levi` of the barred row places $t=\tau(z)$ in the barred fixed Levi centre, and
unfolding `LiftProjection.project` shows that $\bar s\,t$ represents the projected lift
$p$ of $q$.

`EllipticRootFamily.second_kept_projected` computes the image of the retained roots
under the second cover map:
$$
e_2\bigl(\beta^\vee(\mathrm{kept}\,L)\bigr)
=\{y\in b^\vee(L) : (\bar s\,\tau(z))(y)=1\}.
$$
By `S.centralizer`, the image under $e_2$ of all second coroots is the set of barred coroots
$y$ with $(s\,\tau(z))(y)=1$, and $\bar s=s$ by `parameter`. A barred coroot $y$
satisfies $a(x)(y)=0$ for all $x\in\mathfrak a_L$ exactly when it is the coroot of a
root of $L$, by `roots_eq_zeroRoots`. The two descriptions therefore agree. The field
`inducedRoots` of the barred row at $p$ and $t$ then says that the characters of the
induced group map this set onto its coroots, which is `ProjectedRoots`.

## The nonstandard centralizers (third assertion)

The structure `N : NonstandardCentralizers (F.geometry g)` is built from the defining
data: the diagrams `F.ambient g`, the map $r$, the barred root sets $b^\vee(L)$ and the
epsilon root sets $l$ themselves.

* `coordinates` is `S.coordinates`; `barSubset` holds because $b^\vee(L)$ consists of
  coroots.
* `uniqueBar` and `uniqueEps` are `space_injective`.
* `barSpace` holds by definition of the space of $L$. `epsSpace` holds by definition of
  the space of $l$, after `EllipticRootFamily.ambient_first` rewrites the first coroots
  $e_1(\alpha^\vee(l))$ of the ambient diagram as `S.first q '' l`.
* `forward` is `matchRoot_forward`.
* `backward`: the backward Levi of $l$ consists of the barred roots vanishing on
  $\mathfrak a_l\cap\mathfrak a_R=\mathfrak a_l$, so its coroot image is the set of
  coroots $y$ with $a(x)(y)=0$ for all $x\in\mathfrak a_l$.
* `induced`: by `fixGs` and `fixM'` the two centres are the fixed centres of the
  induced group $G_p$ and of $M'$. The Levi chart `induced p` of the barred row and the
  projected roots of the first assertion are the inputs of `torusLeviChart`, which
  gives $Z(G_p)^\Gamma=Z(M')^\Gamma\cap\langle e_2(\beta^\vee(\mathrm{kept}\,L))\rangle^\perp$.

The identities `N.r = S.r`, `N.diagram = F.ambient g` and the barred root sets hold by
construction, and the first coroot images are again `ambient_first`.

## Levi spaces (fourth assertion)

`nonstandardCentralizers` applied to the diagram `F.diagram`, the geometry and `N`
gives `LeviCentralizerSpaces F.diagram S.a` whose root set at $q$ is
$e_2$ of the full range of the second coroots $\beta^\vee$.

## Structure of the module

`rootFamilyCentralizers_of_chart` proves the statement from the fixed-centre equation
of a Levi chart over `B` as a hypothesis; `rootFamilyCentralizers` supplies it from the
second assertion of `torusLeviChart B Γ ℝ`. Only the standard axioms `propext`,
`Classical.choice` and `Quot.sound` are used.
