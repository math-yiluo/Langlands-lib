# Parahoric functors and inflation

This module compares the parahoric functors `Pair.res` and `Pair.ind` of
`Langlands.Representation.Parahoric.Functors` for two compatible sets of
averaging data. It is the Lean form of Crisp–Meir–Onn, Theorem 2.15(5):
parahoric induction and restriction commute with inflation along the quotient
by an open normal subgroup with an Iwahori decomposition.

## Setting

Let $G$, $H$ be compact topological groups, $L$, $L'$ topological groups,
$\iota : L \to G$, $\iota' : L' \to H$ homomorphisms, and `D : Pair ι`,
`D' : Pair ι'` averaging data with subgroups $U, V \le G$ and
$U', V' \le H$. A morphism `Pair.Hom D D'` consists of continuous
homomorphisms $q : G \to H$ and $q_L : L \to L'$ with
$q \circ \iota = \iota' \circ q_L$, $q(U) = U'$ and $q(V) = V'$. Inflation is
the pullback functor `pull` along $q$ or $q_L$.

The case of Crisp–Meir–Onn is $q : G \to G/K$ for an open normal subgroup $K$
with $K = (U\cap K)(L\cap K)(V\cap K)$, with $q_L : L \to L/(L\cap K)$; the
same structure covers the maps $G/K_j \to G/K_i$ between two finite levels.

## Results

- `Pair.Hom.resInfl F : pull F.q F.cont ⋙ D.res ≅ D'.res ⋙ pull F.qL F.contL`.
  Restriction commutes with inflation, with no further hypothesis. The
  isomorphism is the identity on vectors: on the pullback of a smooth
  representation $N$ of $H$, the averages $e_U$, $e_V$ are the averages over
  $q(U) = U'$ and $q(V) = V'$ (`avg_pull`, `Pair.Hom.op_pull`), so both sides are
  the subspace $e_{U'} e_{V'} N$ with the action of $L$ through $q_L$.
- `Pair.Hom.indInfl F hq hqL hK : pull F.qL F.contL ⋙ D.ind ≅ D'.ind ⋙ pull F.q F.cont`
  when $H$ is discrete, $q$ and $q_L$ are surjective (`hq`, `hqL`), and every
  $k$ with $q(k) = 1$ is a product $u\,\iota(l)\,v$ with $u \in U$, $v \in V$ and
  $q_L(l) = 1$ (`hK`). The isomorphism sends a function $f$ on $H$ to $f \circ q$
  (`Pair.Hom.inflFun`). For $q : G \to G/K$ as above, $G/K$ is discrete because
  $K$ is open, and `hK` is the Iwahori decomposition of $K$.

## Proof of the induction statement

Composition with $q$ intertwines the two standard intertwiners
(`Pair.Hom.standard_inflFun`): averaging $f \circ q$ over $U$ and $V$ is
averaging $f$ over $U'$ and $V'$, by `avg_pull` and naturality of averages
(`avg_natural`). Hence it maps `D'.ind M` into `D.ind (pull M)`, injectively
because $q$ is surjective (`Pair.Hom.inflFun_injective`).

For surjectivity, `Pair.standard_avg` shows that the standard intertwiner does
not change when one first averages over a normal subgroup $K$ whose elements
are products $u\,\iota(l)\,v$ with $u\in U$, $v\in V$ and $l$ acting trivially.
Averages over $V$ and over the normal subgroup $K$ commute
(`avg_comm_of_normal`, from `avg_product` and `Subgroup.mul_normal`). On a
$V$-fixed vector $w$, the functional "evaluate at $1$ after averaging over $U$"
is unchanged by $k = u\,\iota(l)\,v$: $v$ fixes $w$, $u$ is absorbed by the
average over $U$, $\iota(l)$ normalizes $U$, and evaluating at $1$ a function
translated by $\iota(l)$ gives the value at $\iota(l)$, equal to the value at
$1$ because $l$ acts trivially (`ev_of_trivial`). Then `map_avg_const` gives the
claim. Applied to $K = \ker q$, the $K$-average of a function $f$ on $G$ is
constant on the fibres of $q$, so it is $f_1 \circ q$ for a function $f_1$ on $H$
(`Pair.Hom.exists_inflFun`). The covariance of $f_1$ under $L'$ uses the
surjectivity of $q_L$, and $f_1$ is smooth because $H$ is discrete. The image of
the standard intertwiner of `D'` at $f_1$ is then the given element of
`D.ind (pull M)`. The bijective components assemble to a natural isomorphism by
`SmoothRep.mkIso` and `Representation.IntertwiningMap.ofBijective`.

## Source

T. Crisp, E. Meir, U. Onn, *A variant of Harish-Chandra functors*,
arXiv:1607.04486v1, Theorem 2.15(5) (`crisp-meir-onn-1607-04486-v1`). There the
statement is made for virtual Iwahori decompositions in the Hecke algebra
setting; here the hypotheses used are explicit on the averaging data. The
setting of an Iwahori decomposition is that of J.-F. Dat, *Finitude pour les
représentations lisses de groupes p-adiques*, arXiv:math/0607405v1,
Définition 2.1 (`dat-math-0607405-v1`).
