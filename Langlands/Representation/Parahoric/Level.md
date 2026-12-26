# Finite-level formulas for the parahoric functors

Let `I : Iwahori G` be an Iwahori decomposition $(U, L, V)$ of a topological
group $G$ (compact from the section on averages onward) with basis $(K_i)$ of
open normal subgroups
(`Langlands.Representation.Parahoric.Iwahori`). Write $U_i$, $V_i$ for the images
of $U$, $V$ in the discrete quotient $G/K_i$ (the subgroups `(I.levelPair i).U`
and `(I.levelPair i).V`) and $\bar g$ for the image of $g \in G$. The quotient
$G/K_i$ is finite when $G$ is compact, as it is from the section on averages
onward; the product statement below holds without compactness. The module states
how the parahoric functors of a representation trivial at level $i$ are computed
by normalized sums in $G/K_i$. They make explicit, for the averaging
realization, the compatibility with inflation from $G/K_i$ of Crisp–Meir–Onn,
Theorem 2.15(5): on representations trivial at level $i$ the parahoric functors
are the finite group functors of $G/K_i$.

## The group algebra idempotent

- `finiteAvg N A`: for a finite subgroup $A$ of a group $H$ (with a `Fintype`
  instance) and a smooth representation $N$ of $H$, the endomorphism
  $|A|^{-1} \sum_{a \in A} a$ of $N$, i.e. the action of the idempotent
  $e_A = |A|^{-1} \sum_{a \in A} a$ of the group algebra $\mathbb{C}[H]$ attached
  to the trivial representation of $A$. `finiteAvg_apply` evaluates it on a
  vector.
- `avg_eq_finiteAvg`: for compact $H$, the average `avg N A` of
  `Langlands.Representation.Parahoric.Average` over a finite subgroup is
  `finiteAvg N A` (by `avg_finite`).

## Product conditions

- `Iwahori.isProduct`: the pair `I.pair` satisfies the closed product condition
  `Pair.IsProduct` of `Langlands.Representation.Parahoric.Product`; this is the
  closedness of $U$, $V$ and the bijectivity of $U \times L \times V \to G$ in the
  definition of an Iwahori decomposition (Dat, Définition 2.1).
- `Iwahori.levelPair_isProduct`: for every $i$ (and $G$ a topological group, so
  that $G/K_i$ is discrete), the images $U_i$, $L_i$, $V_i$ in $G/K_i$ satisfy
  `Pair.IsProduct` for `I.levelPair i`: $U_i$, $V_i$ are closed since $G/K_i$ is
  discrete, and multiplication $U_i \times L_i \times V_i \to G/K_i$ is bijective.
  Surjectivity comes from $G = ULV$. For injectivity, if
  $u l v K_i = u' l' v' K_i$, write $u' l' v' = u l v k$ with $k \in K_i$ and
  decompose $(lv) k (lv)^{-1} = a b c$ with $a \in U \cap K_i$,
  $b \in L \cap K_i$, $c \in V \cap K_i$ (the decomposition of $K_i$ in the
  definition). Then
  $u' l' v' = (ua)(bl)(l^{-1} c l\, v)$ with $l^{-1} c l \in V \cap K_i$, since
  $L$ normalizes $V$ and $K_i$ is normal, so uniqueness in $G = U \times L \times V$
  gives $u' = ua$, $l' = bl$, $v' = l^{-1} c l\, v$, which have the same images
  as $u$, $l$, $v$ in $G/K_i$. When $G$ is compact, each discrete quotient
  $G/K_i$ is finite, so the results of the `Product`, `Biadjunction` and
  `Irreducible` modules for closed products of compact groups apply at every
  level. Without compactness the quotient can be infinite: for an infinite
  discrete group $G$, the decomposition $U = G$, $L = V = K_i = \{1\}$ satisfies
  the hypotheses.

## Averages and restriction

Let $N$ be a smooth representation of $G$ on which $K_i$ acts trivially, and
`I.descendG i N hN` the representation of $G/K_i$ it defines
(`Langlands.Parahoric.descend`).

- `Iwahori.avg_level`: for a subgroup $A$ of $G$, the average over $A$ on $N$
  equals the average over the image of $A$ in $G/K_i$ on the descended
  representation (an instance of `avg_transport` for the identity map, which is
  equivariant along $G \to G/K_i$ by `descendRep_apply`).
- `Iwahori.project_level`: the ordered average $e_U e_V x$ defining parahoric
  restriction (`Pair.project`) equals the ordered average at level $i$. The proof
  applies `avg_level` to $V$ and then to $U$.
- `Iwahori.project_level_finite`: given `Fintype` instances on $U_i$ and $V_i$
  (any instances, for example `Fintype.ofFinite`),
  $$e_U e_V x = |U_i|^{-1} \sum_{u \in U_i} u \cdot \Big(|V_i|^{-1}
  \sum_{v \in V_i} v \cdot x\Big),$$
  with $U_i$, $V_i$ acting through the descended representation. It is
  `project_level` followed by `Pair.project_finite` at level $i$.
- `Iwahori.project_level_finiteAvg`: in group algebra form,
  $e_U e_V x = e_{U_i} e_{V_i} x$ with `finiteAvg` over $U_i$ and $V_i$ acting
  on the descended representation; it is `project_level` followed by
  `avg_eq_finiteAvg` twice.
- `Iwahori.resOfLevel_inv_val` and `Iwahori.resOfLevel_hom_val`: the isomorphism
  `Iwahori.resOfLevel` and its inverse are the identity on underlying vectors.

## Induction

- `Iwahori.standard_level_finite`: for a representation $M'$ of the level-$i$
  middle group, a smooth function $f$ on $G/K_i$ in the coinduced space and
  $g \in G$, the standard intertwiner of `I.pair` applied to the inflation
  $f \circ q$ (`Pair.Hom.inflFun`) takes at $g$ the value
  $$|U_i|^{-1} \sum_{u \in U_i} |V_i|^{-1} \sum_{v \in V_i} f(u\,v\,\bar g).$$
  It combines `Pair.Hom.standard_inflFun` (the standard intertwiner commutes
  with inflation) with `Pair.standard_finite` at level $i$.
- `Iwahori.indOfLevel_inv_ev`: for $M$ a smooth representation of $L$ on which
  $L \cap K_i$ acts trivially, the inverse of `Iwahori.indOfLevel` sends a
  function $\bar f$ in the level-$i$ parahoric induction to $g \mapsto \bar f(\bar g)$.
- `Iwahori.indOfLevel_hom_ev`: correspondingly, every $F$ in `I.pair.ind.obj M`
  satisfies $F(g) = \bar F(\bar g)$, where $\bar F$ is the image of $F$ under
  `indOfLevel`. Together with `Pair.standard_finite` at level $i$ this computes
  parahoric induction by normalized sums over $U_i$ and $V_i$.

The helper lemmas `hom_inv_apply` and `inv_hom_apply` state that the two
components of an isomorphism of smooth representations are mutually inverse on
vectors; they give the `hom` statements from the `inv` statements.

## Sources

T. Crisp, E. Meir, U. Onn, *A variant of Harish-Chandra functors*,
arXiv:1607.04486v1, Theorem 2.15(5) (`crisp-meir-onn-1607-04486-v1`).
J.-F. Dat, *Finitude pour les représentations lisses de groupes p-adiques*,
arXiv:math/0607405v1, Définition 2.1 (`dat-math-0607405-v1`).
