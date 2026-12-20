# The two Levi operations from the nonstandard root descriptions

`Langlands.Endoscopy.Weighted.nonstandardCentralizers` proves
[`NonstandardCentralizersStatement`](NonstandardCentralizers.md). The statement concerns
the real spaces of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§6.3 (4)–(8), pp. 161–162 (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). The proof
uses the following Library theorems.

* `diagramRootScale` ([DiagramRootScaleProof](DiagramRootScaleProof.md)). It gives
  $\pi f e_2(b_i^\vee)=k_i\,e_1(a_i^\vee)$ with an integer $k_i>0$ for matched
  coroots $a_i$, $b_i$.
* `ellipticLiftCenters` ([EllipticLiftCentersProof](EllipticLiftCentersProof.md)).
  Its ordinary branch gives $M\subseteq M'$ for the barred lifts. The same module
  provides `torusDirections_mono`.
* `leviCenterProduct` ([LeviCenterProductProof](LeviCenterProductProof.md)). Both
  members of a Levi centre pair are cut out by characters.
* `mem_torusDirections_latticeAnnihilator` and
  `torusDirections_le_of_relIndex_ne_zero`, both from
  [RealDualTorusProof](RealDualTorusProof.md).

## Cuts and centralizers

Write $\mathrm{Cut}_\Phi(R)$ for `cutByCoroots B a R Φ`. It consists of the
$x\in R$ with $a(x)(y)=0$ for all $y\in\Phi$. Write $C_\Psi(U)$ for
`centralizerSpace B a R Ψ U`, as in
[LeviCentralizerSpaces](LeviCentralizerSpaces.md). The module proves four facts
about them.

* `centralizerSpace_eq_cut`:
  $C_\Psi(U)=\mathrm{Cut}_{\Psi_U}(R)$, where
  $\Psi_U=\{y\in\Psi : a(u)(y)=0\text{ for all }u\in U\}$. This is the definition
  rearranged.
* `centralizerSpace_cut`: if $\Phi\subseteq\Psi$ then
  $C_\Psi(\mathrm{Cut}_\Phi(R))=\mathrm{Cut}_\Phi(R)$. Every $y\in\Phi$ vanishes on
  the cut, so it is among the equations imposed by $C_\Psi$. Conversely, a vector of
  the cut satisfies every equation vanishing on the cut.
* `map_cutByCoroots`: $a(\mathrm{Cut}_\Phi(R))$ is the cut of $a(R)$ by the same
  equations, evaluated directly on $a(R)$. The equations only involve $a(x)$.
* `latticeAnnihilator_sup`: the annihilator of $A+C$ in the dual torus is the
  intersection of the annihilators of $A$ and $C$. A character trivial on $A$ and on
  $C$ is trivial on $A+C$, because its kernel is a subgroup.

The first assertion of the statement is `torusDirections_inf_closure`. Let
$S=A^\perp$ and $\Phi\subseteq Y$. Then
$S\cap\langle\Phi\rangle^\perp=(A+\langle\Phi\rangle)^\perp$. By
`mem_torusDirections_latticeAnnihilator`, a real direction $v$ of this group is a
homomorphism $Y\to\mathbb R$ vanishing on $A+\langle\Phi\rangle$, that is, on $A$
and on $\Phi$. Vanishing on $A$ means $v$ is a direction of $S$.

## The matched coroot equations

Fix a lift $q$ and the diagram $P$ = `N.diagram q`. Let $x\in\mathfrak a_R$ and
let $i$ be a root index of the first system. `eval_matched` computes
$$
a(x)\bigl(e_2(b_i^\vee)\bigr)=h(x)\bigl(f e_2(b_i^\vee)\bigr)
=r(x)\bigl(\pi f e_2(b_i^\vee)\bigr)=k_i\,r(x)\bigl(e_1(a_i^\vee)\bigr).
$$
The first step is the definition of $a$. The second is `coordinates`, together with
the agreements `quotient` and `projection` of $P$ with the geometry. The last is
`diagramRootScale`. Since $k_i\neq0$, `eval_matched_eq_zero_iff` says that the two
equations have the same solutions in $\mathfrak a_R$. Hence `cut_first` holds: the
cut of $\mathfrak a_R$ by `first I` under $r$ equals its cut by
`second (matchRoot '' I)` under $a$.

`second_kept` identifies $\Psi_{\mathfrak a_L}$ for $\Psi$ = `second univ`. This
set consists of the second coroots vanishing on $\mathfrak a_L$, which is
`second (kept L)`. By `epsSpace`, `cut_first` and `forward`, `aε_forward` gives
$$
\mathfrak a_\epsilon(\mathrm{forward}\,q\,L)
=\mathrm{Cut}_{\mathrm{second}(\mathrm{kept}\,L)}(\mathfrak a_R).
$$

## Directions of the barred centres

The coordinate map is $a=\mathrm{res}_j\circ\mathrm{res}_i\circ h$, since
$f=i\circ j$ (`EllipticCenterGeometry.map_a_factored`).

* `EllipticCenterGeometry.map_aL`: by `barredSpace`, `restrictL` of the barred
  projection and `targetL`, the image $a(\mathfrak a_L)$ is the direction space of
  `(X.barred L).fixedG`. The ordinary induction has `(X.barred L).G` equal to
  `(X.barred L).fixedG`.
* `EllipticCenterGeometry.torusDirections_M'`: `(X.barred L).M'` and
  `(X.barred L).fixedM` have the same directions. The ordinary induction has
  $M$ = `(X.barred L).M` equal to `fixedM`. Levi ellipticity says that $M\cap M'$
  has finite index in $M'$, so `torusDirections_le_of_relIndex_ne_zero` gives one
  inclusion. The ordinary branch of `ellipticLiftCenters` gives $M\subseteq M'$,
  and monotonicity of directions gives the other.
* `EllipticCenterGeometry.map_aR`: by `barredBase`, `restrictR`, `targetR` and the
  previous item, $a(\mathfrak a_R)$ is the direction space of $M'$.

## Assembly

`nonstandardCentralizers` takes the ambient subsystem `roots q` to be
`second univ`. It lies among the barred coroots by `subsystem`. The two injectivity
fields are copied from the hypotheses. Let $\Phi$ be the set of barred coroots.

* `bar`: $\mathfrak a_L$ is the cut by `barRoots L`, a subset of $\Phi$, so
  `centralizerSpace_cut` applies.
* `eps`: by `epsSpace` and `cut_first`, $\mathfrak a_\epsilon$ is a cut by a subset
  of `second univ`. Then `centralizerSpace_cut` applies.
* `forward`: combine `aε_forward`, `centralizerSpace_eq_cut` and `second_kept`.
* `backward`: by `barSpace` and `backward`, $\mathfrak a_L(\mathrm{backward}\,q\,l)$
  is the cut by $\Phi_{\mathfrak a_\epsilon}$. This is
  $C_\Phi(\mathfrak a_\epsilon)$ by `centralizerSpace_eq_cut`.
* `ambient` is `map_aL`.
* `induced`: by `aε_forward`, `map_cutByCoroots` and `map_aR`, the image of the
  forward epsilon space is the cut of the directions of $M'$ by
  `second (kept L)`. By the hypothesis `induced`, the induced fixed centre is
  $M'\cap\langle\mathrm{second}(\mathrm{kept}\,L)\rangle^\perp$.
  `torusDirections_inf_closure` computes its directions as the same cut. Here $M'$
  is cut out by characters by `leviCenterProduct`.
* `diagonal` and `diagonalInduced`: in the ordinary induction `(X.barred L).G` is
  `fixedG`, a member of the Levi centre pair `original`. Every induced fixed centre
  is a member of a pair `induced`. `leviCenterProduct` shows that both are cut out
  by characters.

The selected spaces are cuts. Thus the double centralizer fixes them, and in each
direction the centralizer is computed by evaluating on the roots vanishing on the
defining space. The integral comparison of the two coroot systems enters only
through the positivity of the multiplier $k_i$.
