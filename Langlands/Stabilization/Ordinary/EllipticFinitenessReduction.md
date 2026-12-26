# Reduction of the finiteness of $\mathcal E_{\mathrm{ell}}(G,V)$ to three standard theorems

The module `Langlands.Stabilization.Ordinary.EllipticFinitenessReduction` states that the [finiteness of the ordinary elliptic index set](EllipticFiniteness.md) follows from three standard theorems.

## Statement

`EllipticFinitenessReductionStatement` is the implication
$$
\texttt{MatrixMaximalTorusConjugacyStatement}\to\texttt{MatrixSemisimpleMaximalTorusStatement}\to\texttt{UnramifiedOpenSubgroupsFiniteStatement}\to\texttt{EllipticFinitenessStatement}.
$$
The hypotheses are:

* `Langlands.Stabilization.StandardModel.MatrixMaximalTorusConjugacyStatement` ([page](../StandardModel/MatrixTorusConjugacy.md)): maximal tori of a Zariski-closed, connected subgroup of $\mathrm{GL}_n(\mathbb C)$ are conjugate under the subgroup (Borel, *Linear Algebraic Groups*, Corollary 11.3(1)).
* `Langlands.Stabilization.StandardModel.MatrixSemisimpleMaximalTorusStatement` ([page](../StandardModel/MatrixSemisimpleTorus.md)): every semisimple element of such a subgroup lies in a maximal torus of it (Borel, *Linear Algebraic Groups*, Theorem 11.10).
* `Langlands.Stabilization.Ordinary.UnramifiedOpenSubgroupsFiniteStatement` ([page](UnramifiedOpenSubgroups.md)): for a number field $F$, only finitely many open normal subgroups of $\mathrm{Gal}(\bar F/F)$ of bounded index contain the images of the inertia subgroups at all finite places outside a finite set (Hermite–Minkowski; Neukirch, *Algebraic Number Theory*, III (2.13)).

The conclusion `Langlands.Stabilization.Ordinary.EllipticFinitenessStatement` asserts `Finite (S.EellOutside V)` for every number field $F$, global setting $S$ and admissible finite set of places $V$ with `DenseInertiaOutside S V`.

## Mathematical origin

Finiteness of $\mathcal E_{\mathrm{ell}}(G,V)$ is used by Arthur, *A stable trace formula I. General expansions*, §4, pp. 57–58, and by Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, Préface, p. xxvi. The standard argument for it rests on the three theorems above; the statement makes that dependence explicit:

* Up to conjugation in $\hat G$ the semisimple element $s$ of a datum lies in a fixed maximal torus $\hat T$ of $\hat G$ (the second and first hypotheses applied to $\hat G$). Then $\hat H=\mathrm{Cent}(s,\hat G)^0$ contains $\hat T$ and is determined by which pairs of diagonal characters of $\hat T$ agree at $s$, which allows finitely many possibilities.
* Using conjugacy of maximal tori in $\hat H$ (the first hypothesis), elements of $\mathcal H$ can be chosen to normalize $\hat T$. Their action on $\hat T$ lies in a finite group of automorphisms of $\hat T$, and the action of $\mathrm{Gal}(\bar F/F)$ obtained in this way factors through an open normal subgroup of bounded index. Unramifiedness of the datum outside $V$, together with `DenseInertiaOutside S V`, puts the images of inertia at the finite places outside $V$ into that subgroup, so the third hypothesis leaves finitely many possibilities for it.
* Ellipticity bounds the order of $s$ modulo the centre of $\hat G$, which leaves finitely many possibilities for $s$ up to the equivalence of data.

The module states the implication and does not prove it.
