# Finiteness of the ordinary elliptic index set

`Langlands.Stabilization.Ordinary.EllipticFinitenessStatement` states that
for a number field $F$, a global setting $S$ and an admissible finite set of
places $V$, the set $\mathcal E_{\mathrm{ell}}(G,V)$ is finite provided the
local projections detect inertia as specified below. This module states the
finiteness result and proves three elementary facts about the local hypothesis.

## Which data are counted

Arthur, *A stable trace formula I. General expansions*, §4, pp. 57–58,
defines the indexing sets for ordinary global endoscopy. Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
Préface, p. xxvi, explicitly use finiteness in the inductive definition of
the stable distribution. The statement here isolates the finiteness needed
for the ordinary sum, using the [global indexing sets](../../Endoscopy/Global/EllipticData.md)
and including the identity datum whenever it belongs to the set.

`S.EellOutside V` is a quotient of global standard endoscopic data. Its
representatives are relevant, elliptic and unramified outside $V$. Relevance
allows a realization of an equivalent datum. The quotient uses the ambient
dual group equivalence, so choices of realization or auxiliary transfer data
do not occur as additional indices. The separate assumption `S.IsAdmissible V`
requires $V$ to contain `S.ramified`. The conclusion `Finite (S.EellOutside V)`
permits `Fintype.ofFinite` in the [ordinary distribution sums](FormalReduction.md).
It gives no enumeration of representatives and no assertion about the union
over all $V$.

## The inertia condition

Write $p_v$ for the projection of the local Weil-type group onto its image in
the absolute Galois group of $F_v$, and $I_v$ for Galois inertia.
`DenseInertiaOutside S V` asks at every finite $v\notin V$ for
$$
I_v \subseteq \overline{p_v(p_v^{-1}(I_v))}.
$$
The closure is in the local absolute Galois group. `S.localDense` concerns
the entire projection. Density in a group alone does not imply density on
intersecting with a closed subgroup. This distinction matters because
`S.IsUnramifiedAt` tests lifts only on `S.weilInertia v`, the preimage of
$I_v$. The condition concerns the arithmetic model of the local groups and
is independent of the endoscopic datum.

* `DenseInertiaOutside.mono` restricts the condition to the places outside
  a larger finite set.
* `denseInertiaOutside_of_le_range` lifts each inertia element and applies
  inclusion in the closure. The range hypothesis holds for the identity
  Galois projection. For a Weil pullback it follows from
  `Langlands.Weil.projection_comp_inertiaInclusion` once the kernel defining
  the pullback inertia is identified with $I_v$.
* `DenseInertiaOutside.subset_of_isClosed` passes a closed condition from
  the image of Weil inertia to Galois inertia by minimality of the closure.
  One application is a kernel of a continuous action on a finite discrete set.
