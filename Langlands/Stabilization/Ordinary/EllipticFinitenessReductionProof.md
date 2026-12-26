# Proof of the reduction of the finiteness of $\mathcal E_{\mathrm{ell}}(G,V)$

The module `Langlands.Stabilization.Ordinary.EllipticFinitenessReductionProof` proves
`Langlands.Stabilization.Ordinary.EllipticFinitenessReductionStatement`
([page](EllipticFinitenessReduction.md)) as the theorem
`Langlands.Stabilization.Ordinary.ellipticFinitenessReduction`. Assuming the conjugacy of maximal
tori in connected Zariski-closed subgroups of $\mathrm{GL}_n(\mathbb C)$, the existence of maximal tori
through semisimple elements, and the Hermite–Minkowski finiteness statement
`UnramifiedOpenSubgroupsFiniteStatement`, it gives
`Finite (S.EellOutside V)` for every global setting $S$ and admissible $V$ with
`DenseInertiaOutside S V`.

The finiteness steps are in [`EllipticConfigurations`](EllipticConfigurations.md). This module
supplies a fixed maximal torus of $\hat G$, conjugates every datum of $\mathcal E_{\mathrm{ell}}(G,V)$
into a configuration around it, and compares classes. The auxiliary declarations are in the
namespace `Langlands.Stabilization.Ordinary.EllipticTorus`.

## A torus frame

`exists_torusFrame S` produces a `TorusFrame S`. The quasi-split inner form $G^*$ of $S$
(`S.twist.star.G`, quasi-split by `S.twist.quasiSplit`) has a pinning with a maximal torus
(`Langlands.Stabilization.Elliptic.DualRealization.exists_basedPinning`, `choiceOfTorus`;
[page](../Elliptic/DualRealization/Pinning.md)). The dual model `S.dualModel` of $G^*$
([page](../Elliptic/DualModel.md)) attaches to it a dual torus embedding: injective, with image in
$\hat G$, diagonalized by a matrix $p$, and equal to its own centralizer in $\hat G$. Its image is a
diagonalized torus by `isMatrixTorus_range` ([page](../Elliptic/DualRealization/MatrixTorus.md)),
using a basis of the cocharacter lattice, which is free of finite rank
(`IsSplitTorus.free_finite_cocharacterLattice`). `Setting.dual_eq_galois` identifies $\hat G$ with
the dual group of the Galois form.

`TorusFrame.isMaximal` shows that the torus of a frame is a maximal torus of $\hat G$.
`algebraic_dual` and `isConnected_dual` show that $\hat G$ is Zariski closed and connected. Then
`exists_conj_mem` applies the two hypotheses on tori to $\hat G$: a semisimple $g\in\hat G$ lies in
a maximal torus of $\hat G$, which is conjugate under $\hat G$ to the torus of the frame.

## Conjugation

* `conjHomeomorph x` is $g\mapsto xgx^{-1}$ as a homeomorphism; by `image_conjHomeomorph`, the image of
  $A$ is $\{g : x^{-1}gx\in A\}$. `image_connectedComponentIn_conj` moves identity components across
  it (`Homeomorph.image_connectedComponentIn`).
* `conjGroup x 𝒢` is the pointwise conjugate $(x,1)\,\mathcal G\,(x,1)^{-1}$; `mem_conjGroup`,
  `conj_mem_conjGroup`, `mem_dualOf_conjGroup` and `coe_dualOf_conjGroup` describe its elements and
  its intersection with $\mathrm{GL}_n(\mathbb C)$.
* `center_conj`: elements of $Z(\hat G)$ are fixed by conjugation under $\hat G$, for any matrix
  L-group. `conj_mul_conj_inv` and `mul_conj_mul_inv_mem` are the group-theoretic identities used for
  equivalences and for the cocycle condition.
* `IsPreConfig.conj`: if $x\in\hat G$, conjugating a pre-configuration $(\mathcal G,s,\sigma)$ by $x$
  gives the pre-configuration $(x\mathcal Gx^{-1},xsx^{-1},\sigma)$. Each field is checked
  separately. For $\mathcal G\cap\hat G=\mathrm{Cent}(s,\hat G)^0$, conjugation carries
  $\mathrm{Cent}(s,\hat G)$ onto $\mathrm{Cent}(xsx^{-1},\hat G)$ (`image_conj_centSet`) and identity
  components onto identity components. Zariski closure follows from `Algebraic.map_conj`,
  connectedness from the continuity of conjugation, and ellipticity from
  `centralSet_conj_subset` together with `center_conj`.

## From data to configurations

* `exists_mem_group`: a datum meets every fibre over $W$ (from its continuous section `split`).
* `isPreConfig_of_datum`: let $E$ be an elliptic datum unramified outside $V$, with a realization
  $R$ (`Langlands.Endoscopy.Global.Realization`). Let $\sigma$ be a continuous homomorphism with
  $(\sigma(\gamma),\gamma)$ in the Galois form of $R$ for all $\gamma$. Then
  $(\mathcal H,s,\sigma)$ is a pre-configuration. The dual group of $R$ equals
  $\mathcal H\cap\hat G$ (`R.dual_eq`), so it is Zariski closed (`R.dualModel.algebraic`) and
  connected (`R.connected`). The cocycle condition comes from `E.datum.conj` and
  `E.datum.isCocycle`. For the field `fibre`, take $w$ with $\sigma(\mathrm{proj}\,w)=1$ and a lift
  $(g_0,w)\in\mathcal H$. The field `R.outer` gives $g$ with $(g,\mathrm{proj}\,w)$ in the Galois
  form, and $h\in\mathcal H\cap\hat G$, such that $g_0$ acts on $\mathcal H\cap\hat G$ as $gh$. Since
  $(1,\mathrm{proj}\,w)$ also lies in the Galois form, $g$ lies in its dual group, so
  $(gh)^{-1}g_0$ is a lift of $w$ centralizing $\mathcal H\cap\hat G$.
* `exists_isConfig`: $\sigma$ is a continuous section from `R.dualModel.section_exists`. Since $s$
  is a semisimple element of $\hat G$, `exists_conj_mem` gives $x\in\hat G$ with
  $xsx^{-1}$ in the torus of the frame, and `IsPreConfig.conj` gives a configuration.

## The main theorem

`ellipticFinitenessReduction` fixes a frame. Each class in `S.EellOutside V` has a representative
$D$. By the definition of relevance, $D$ is equivalent to a datum $E$ with a realization, and $E$
represents the same class (`IsEllipticOutside.of_equivalent`). Choose, for each class, such an
$E$, an element $x$ and a section $\sigma$ from `exists_isConfig`. Send the class to the invariant
of the configuration $(x\mathcal H_Ex^{-1},xs_Ex^{-1},\sigma)$; the set of such invariants is
finite by `finite_invariants`. The map is injective: if two classes have the same invariant,
`IsConfig.eq_of_invariant_eq` gives $x_1\mathcal H_1x_1^{-1}=x_2\mathcal H_2x_2^{-1}$ and
$x_1s_1x_1^{-1}=z\,x_2s_2x_2^{-1}$ with $z\in Z(\hat G)$. Hence $x_2^{-1}x_1$ is an equivalence from
$E_1$ to $E_2$ in the sense of `IsEquivalence` ([page](../../Endoscopy/Data/LocalizationOut.md)),
and the classes are equal. So `S.EellOutside V` is finite (`Finite.of_injective`).

The proof uses only the three hypotheses of the statement and results proved in the Library; it
does not use `Langlands.Endoscopy.Global.Setting.RealizationTransportStatement`.
