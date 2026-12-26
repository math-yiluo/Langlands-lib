# Iwahori decompositions of profinite groups

## The structure

`Iwahori G` is an Iwahori decomposition in the sense of Dat, Définition 2.1. For
a topological group $G$ it consists of

- closed subgroups $U$, $L$, $V$ of $G$ such that $L$ normalizes $U$ and $V$
  (`normU`, `normV`);
- bijectivity of the product map $U \times L \times V \to G$,
  $(u,l,v) \mapsto u l v$ (`bijective`);
- a sequence $(K_i)_{i\in\mathbb N}$ of open normal subgroups (`isOpen_K`,
  `normal_K`) forming a basis of neighbourhoods of $1$ (`basis`), with
  $K_i = (U\cap K_i)(L\cap K_i)(V\cap K_i)$ as sets (`decomp`).

Dat writes $(U, M, \bar U)$ for $(U, L, V)$ and works with a profinite group;
the structure itself records the data and axioms, and profiniteness enters
through the instance hypotheses of the results that use it (compactness below).
Crisp–Meir–Onn, Definition 2.1, asks for an Iwahori decomposition that the
product maps on $G$ and on arbitrarily small open normal subgroups $K$ be
homeomorphisms; for a profinite group these continuous bijections from compact
spaces to Hausdorff spaces are homeomorphisms, and Dat's sequence $(K_i)$
supplies such subgroups. The Lean structure follows Dat.

`Iwahori.exists_mul_mul` unpacks `decomp`: each $k \in K_i$ is $u l v$ with
$u \in U\cap K_i$, $l \in L\cap K_i$, $v \in V\cap K_i$.

## Averaging data at each level

- `Iwahori.pair : Pair I.L.subtype` has the subgroups $U$, $V$ and the
  inclusion of $L$; its functors `I.pair.res` and `I.pair.ind` are the
  parahoric restriction and induction of `Langlands.Representation.Parahoric.Functors`.
- `Iwahori.levelL i` is the image of $L$ in $G/K_i$, and
  `Iwahori.levelPair i : Pair (I.levelL i).subtype` has the images of $U$ and
  $V$ in the finite group $G/K_i$ (`Iwahori.finite`; the quotient is discrete,
  `Iwahori.discrete`). The images of $U$ and $V$ are normalized by the image of
  $L$ by `Subgroup.le_normalizer_map`.
- `Iwahori.levelHom i : I.pair.Hom (I.levelPair i)` is the quotient map
  $G \to G/K_i$ with its restriction $L \to L K_i/K_i$, and
  `Iwahori.changeHom h : (I.levelPair j).Hom (I.levelPair i)` for
  $K_j \le K_i$ is the map $G/K_j \to G/K_i$.

## Independence of level

These are the instances of `Pair.Hom.resInfl` and `Pair.Hom.indInfl`
(`Langlands.Representation.Parahoric.Inflation`), i.e. Crisp–Meir–Onn,
Theorem 2.15(5), for actual Iwahori decompositions:

- `Iwahori.resLevel i : pull q ⋙ I.pair.res ≅ (I.levelPair i).res ⋙ pull q_L`;
- `Iwahori.indLevel i : pull q_L ⋙ I.pair.ind ≅ (I.levelPair i).ind ⋙ pull q`;
- `Iwahori.resChange h` and `Iwahori.indChange h`, the same between levels
  $j$ and $i$ when $K_j \le K_i$.

Here $q$ and $q_L$ are the components of `levelHom i` (resp. `changeHom h`).
The hypotheses of `indInfl` hold: the quotient maps are surjective, the target
is discrete, and an element of the kernel $K_i$ is $u l v$ with $l \in L\cap K_i$
by `decomp`, so that $q_L(l) = 1$. Thus restriction and induction of a
representation inflated from level $i$ can be computed on the finite group
$G/K_i$, and the result does not depend on the level.

## Descent to a finite level

The section `Descent` treats a surjective homomorphism $q : A \to B$:

- `exists_open_trivial`: a finite-dimensional smooth representation of $A$ is
  trivial on an open neighbourhood of $1$, namely the intersection of the open
  subgroups fixing the vectors of a basis.
- `descendRep`, `descend`: a representation of $A$ trivial on $\ker q$ factors
  through $B$ (via `MonoidHom.liftOfRightInverse`, applied to the
  representation viewed as a homomorphism into the unit group); it is smooth
  when $B$ is discrete. `descendRep_apply` says that $q(a)$ acts as $a$.
- `descendIso`: inflating the descended representation along $q$ gives back
  the original one, by the identity map.

For an Iwahori decomposition:

- `Iwahori.exists_level_trivial`: a finite-dimensional smooth representation of
  $L$ is trivial on $L\cap K_i$ for some $i$, since its open trivial
  neighbourhood of $1$ in $L$ contains some $L \cap K_i$, the $K_i$ forming a
  basis of neighbourhoods of $1$; `Iwahori.exists_level_trivial'` is the same
  for a representation of $G$ and some $K_i$.
- `Iwahori.descendL i M hM` and `Iwahori.descendG i N hN` are the descended
  representations of the level-$i$ middle group and of $G/K_i$.
- `Iwahori.indOfLevel i M hM`: if $L\cap K_i$ acts trivially on $M$, then
  `I.pair.ind.obj M` is isomorphic to the inflation along $G \to G/K_i$ of the
  level-$i$ parahoric induction of `descendL i M hM`.
- `Iwahori.resOfLevel i N hN`: if $K_i$ acts trivially on $N$, then
  `I.pair.res.obj N` is isomorphic to the inflation along $L \to LK_i/K_i$ of
  the level-$i$ parahoric restriction of `descendG i N hN`.

Both compose `descendIso` with `indLevel` and `resLevel`. Together with
`exists_level_trivial` they say that the parahoric functors on
finite-dimensional smooth representations are computed by the finite group
functors at any level at which the representation is trivial.

## Sources

J.-F. Dat, *Finitude pour les représentations lisses de groupes p-adiques*,
arXiv:math/0607405v1, Définition 2.1 (`dat-math-0607405-v1`). T. Crisp,
E. Meir, U. Onn, *A variant of Harish-Chandra functors*, arXiv:1607.04486v1,
Definition 2.1 and Theorem 2.15(5) (`crisp-meir-onn-1607-04486-v1`).
