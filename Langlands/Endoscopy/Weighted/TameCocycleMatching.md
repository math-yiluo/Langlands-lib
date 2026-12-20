# Tame representatives of torus classes with matching leading coefficients

Let $F$ and $L$ be nonarchimedean local fields and let $P$ and $Q$ be
`LabelField` coordinates on them for the same residue quotient
$\pi_0 : \mathrm{Gal}(\bar k/k) \to \Gamma$. Each consists of a base frame,
a `TameFrame` (a residue identification of the maximal unramified extension
with $\bar k$ and compatible roots $\varpi_e$ of the uniformizer, $p \nmid e$),
whose `tameField` is generated over $F^{\mathrm{ur}}$ by these roots, and a
`TameGrading` on that field. They also carry the condition
`TameFrame.MatchesQuotient`, under which the given unramified quotient of the
field agrees with $\pi_0$. Let

* `A : LabelledChart P ρ S l T` be a labelled chart on an $F$-torus $T$, and
* `B : LabelledChart Q ρ S l U` be one on an $L$-torus $U$,

over the **same** list `l`. Their fields `characters` identify the based
character lattice $X$ with the geometric character lattices of $T$ and $U$.
`LabelledChart.projection` sends $y \in Y$ to the image of the corresponding
geometric cocharacter in the Galois coinvariants.

## Definitions

* `geometricValue χ t` is the value $\chi(t) \in (F^{\mathrm{sep}})^\times$
  of a geometric character $\chi$ at a point $t \in T(F^{\mathrm{sep}})$.
  It is `Lie.characterValue` applied after the identification
  `Lie.affineBaseChangeEquiv` of points of the base change with points of $T$.
* `TrivialOffTame P z` says that $z(g) = 1$ for every
  $g \in \mathrm{Gal}(F^{\mathrm{sep}}/F)$ that fixes `P.tame.tameField`
  pointwise. That field is generated over $F^{\mathrm{ur}}$ by roots of the
  uniformizer of all orders prime to $p$, so it is the maximal tamely ramified
  extension and this is triviality on wild inertia.
* `TameReductionMatch P Q eT eU z z'` concerns maps $z$, $z'$ on the two
  absolute Galois groups with values in $T(F^{\mathrm{sep}})$ and
  $U(L^{\mathrm{sep}})$. Take a `TameOperator` $\tau$ and automorphisms
  $g$, $g'$ whose restrictions $\sigma$, $\sigma'$ to the two tame fields
  satisfy `τ.Realizes P.tame σ` and `τ.Realizes Q.tame σ'`. Then for every
  $\chi \in X$ there are $a$ in the tame field of $F$ and $b$ in that of $L$
  with
  $$a = (e_T\chi)(z(g)), \qquad b = (e_U\chi)(z'(g')),$$
  and `SameGradedTerm P.grading.graded Q.grading.graded a b`. That predicate
  of the module `RootLeading` says that the graded valuations agree and that
  the reductions `graded.reduce r` in $\bar k$ agree at every depth $r$ where
  both are defined. Here $a$ and $b$ are nonzero, so this says that $a$ and
  $b$ have a common graded valuation $s \in \mathbb{Q}$ and the same leading
  coefficient `graded.reduce s` (`SameGradedTerm.of_nonzero` gives the
  converse).

By `TameGrading.val_eq` the graded valuation is the valuation normalized on
the **base** field, with value $1$ at the uniformizer. It is not the
normalized valuation of a splitting field. By `TameGrading.reduce_eq` the
leading coefficient at depth $s$ is the residue of $a$ divided by the power
of the chosen roots given by `TameFrame.power`, read in $\bar k$ through the
frame. So the two valuations, and the two leading coefficients, are compared
through the common coordinates of the two frames.

## Statement

`TameCocycleMatchingStatement` assumes Waldspurger's prime condition
`WaldspurgerGood N (ringChar k)` with $\operatorname{rank}_{\mathbb Z} X \le N$
and that $T$ and $U$ are tori. Fix $y \in Y$ and cup-normalized class maps
$d_A$, $d_B$ (`LocalDuality.IsTorusClassMap`). Let $c \in H^1(F, T)$ and
$c' \in H^1(L, U)$ be classes with
$$d_A(c) = \texttt{A.projection}\ y, \qquad d_B(c') = \texttt{B.projection}\ y$$
in the coinvariants, the left sides read in the full coinvariants through the
torsion inclusion. The statement asserts locally constant cocycles $z$ and
$z'$ with $[z] = c$ and $[z'] = c'$ (`LocalDuality.lcClass`) such that
`TrivialOffTame P z`, `TrivialOffTame Q z'` and
`TameReductionMatch P Q A.characters B.characters z z'` hold.

The class maps take values in torsion coinvariants. So the hypotheses can only
be met when both projections of $y$ are torsion, and otherwise the statement is
vacuous. The hypothesis
$y \in \operatorname{span}_{\mathbb Z}(\text{coroots of } S)$ of
`WeightedFacetIndependenceStatement` is not assumed. The universe variables
follow that statement. This module states the proposition and does not prove
it.

## Origin and scope

Waldspurger represents first cohomology over $F$ by cocycles of
$\mathrm{Gal}(F^{\mathrm{ur}}/F)$, trivial on inertia, with values in the
$F^{\mathrm{ur}}$-points of the normalizer of a torus. He chooses the
representatives through their reductions, so that one set of reduced cocycles
serves both fields (E, §1.8, Lemma 1.8.2 and the lifts $d_F$ that follow it,
and §1.9 with the Kottwitz map). The comparison of the two fields
through common tame labels is the setting of C, §7.1. The statement here is
the torus part of that construction in the Library's coordinates. Since
the leading coefficient is read through `TameOperator.Realizes`, the same tame
automorphism is tested on both sides. Correction by lifts of Weyl group elements is
not part of this statement.

The expected argument, which this module does not carry out, takes $e$ prime to
$p$ and divisible by the depth denominators of `l`. Put
$t_0 = \prod_{i<e} g_\zeta^{\,i}\bigl(y(\varpi_e)\bigr) \in T(F^{\mathrm{ur}})$
for an inertia element $g_\zeta$ acting on $\varpi_e$ by a primitive $e$-th
root of unity. Its Kottwitz image is the inertia projection of $y$
(`Geometry.Building.Kottwitz.TorusNormLawAt`). Since the class is torsion,
some unramified norm of $t_0$ is $1$, and the cyclic product of Frobenius
conjugates of $t_0$ is then an unramified cocycle in the class
(`ArithmeticTorusClassStatement`). Its character values are monomials in
$\varpi_e$ and Teichmüller roots of unity. Their exponents are given by
`latticeAction` at automorphisms realizing prescribed tame operators. These
exponents are the same for both fields by `LabelLatticeActionStatement`.

* J.-L. Waldspurger, *Endoscopie et changement de caractéristique* (E),
  §1.7 pp. 10–11, §1.8 pp. 12–14 (Lemma 1.8.2), §1.9 pp. 14–15.
  `waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
  `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`.
* J.-L. Waldspurger, *Endoscopie et changement de caractéristique, intégrales
  orbitales pondérées* (C), §7.1, pp. 1809–1811.
  `waldspurger-2009-changement-integrales-ponderees`, SHA-256
  `583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
