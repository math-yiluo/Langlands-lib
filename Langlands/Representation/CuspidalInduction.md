# Compact induction for cuspidal representations

```lean
import Langlands.Representation.CuspidalInduction

#check Langlands.cuspidalCompactInduction
#check CuspidalInduction.Theorem11
#check CuspidalInduction.TheoremA4
#check CuspidalInduction.NamedOrbits.section12
```

## The inducing pair

Let $F$ be a nonarchimedean local field with residue characteristic $p$ and let $G$ be a connected reductive group over $F$. Write $H=G(F)$, and let $\mathcal B$ be its reduced Bruhat–Tits building. Fix any coefficient field $k$ with $\operatorname{char} k\ne p$. Neither perfection nor a splitting hypothesis on $k$ is required.

For a nonzero smooth representation $(\pi,V)$ the set of levels

$$
\{s\ge 0\mid V^{G(F)_{x,s+}}\ne 0\ \text{for some }x\in\mathcal B\}
$$

has a minimum $r$. Suppose that $\pi$ is irreducible and that its Jacquet quotient for every proper rational parabolic vanishes. Then $\pi$ is admissible. There is a choice, natural under equivariant isomorphisms, of one $H$-orbit of pairs $(x,W)$ with the following properties.

* $H_x$ is the full stabilizer of $x$. It is open and compact modulo the center.
* $W\subseteq V^{G(F)_{x,r+}}$ is a nonzero finite-dimensional smooth irreducible $H_x$-subrepresentation of $V$.
* Inclusion of $W$ into $V$ induces an isomorphism $\mathrm{c\text{-}Ind}_{H_x}^H W \simeq V$.

In the left translation convention $f(gh)=\pi(h)^{-1}f(g)$, the map sends $f$ to
$\sum_{gH_x\in H/H_x}\pi(g)f(g)$. This is a finite sum on the support modulo $H_x$. The [comparison by inversion](CuspidalInduction/LeftSum.md) identifies it with the library's right translation convention. The assignment picks an orbit of actual subspaces in $V$. It does not classify all possible inducing pairs.

## Finite central covers

Let $q:E\to H$ be an open continuous surjection of Hausdorff topological groups with finite central kernel, together with an identification of $\ker q$ with a subgroup of $k^\times$. The genuine condition prescribes this scalar action. Cuspidality uses the Jacquet quotients for the [canonical lifts of the unipotent radicals](CuspidalInduction/RationalInput.md).

At level $s$ a [single section](CuspidalInduction/UnionSection.md) on $\bigcup_x G(F)_{x,s+}$ is equivariant under $E$ and is a continuous homomorphism on each individual group. Occurrence means that some split image fixes a nonzero vector. For every smooth irreducible genuine representation, the occurring levels form a closed ray with a unique occurring section at its endpoint. For a cuspidal representation the inducing subgroup is $q^{-1}(H_x)$, while the fixed-vector condition uses the chosen split image of $G(F)_{x,r+}$. This includes covers with $p\mid |\ker q|$.

## Reading the proof

1. [The main statement](CuspidalInduction/CompactInductionStatement.md) chooses the building data and the two filtration families before quantifying over coefficients, covers and representations. [The filtration formulas](CuspidalInduction/Definition24.md) identify the weak and strict subgroups. [Character filtrations](CuspidalInduction/CharacterFiltration.md) and [parahoric reduction](CuspidalInduction/ParahoricReduction.md) supply the geometric inputs.
2. The [ordinary and genuine statements](CuspidalInduction/RationalStatements.md) use the [inducing map](CuspidalInduction/Statement.md). For covers, [attainment of depth](CuspidalInduction/UnionMinimum.md) uses containment of whole subgroups to restrict a section. The [level filtration](CuspidalInduction/CoverLevel.md) distinguishes full preimages from split images.
3. Starting with depth projectors, [successive refinements](CuspidalInduction/Phase.md) lower the dimension of the support until it is discrete. Irreducibility forces one orbit. [Comparison of histories](CuspidalInduction/History.md) and [the common realization](CuspidalInduction/CommonRealization.md) give the same choice across changes of carrier.
4. [Orbit types](CuspidalInduction/OrbitTypes.md) retain the endomorphism algebra over $k$. For the [simultaneous choice](CuspidalInduction/Simultaneous.md), [the intertwining criterion](CuspidalInduction/PointTransport.md) identifies the transporter of the subspaces with that of their points. At positive ordinary depth the [parabolic test](CuspidalInduction/AllParabolics.md) uses the weak group.

The [proof](CuspidalInduction.lean) combines these results for the ordinary group and its covers. The coefficient condition in Lean is that the image in $k$ of the characteristic of the residue field is nonzero.

## Mathematical source

Martin H. Weissman, *Cuspidal representations of p-adic groups are compactly induced*, version 70, Theorem 1.1 and Appendix A, Theorem A.4. The filtration comparison uses Definition 2.4, the section on the union uses Definition A.2, and the intertwining and parabolic tests refer to §12.

## Comparison with version 101

The original [version 70](https://github.com/MartyWeissman/compact-induction-theorem/blob/ed183e6459395ec3f0e37f6609702271bb9f9ec3/CI-induction-70.pdf) numbering is retained throughout the source. In [version 101](https://github.com/MartyWeissman/compact-induction-theorem/blob/b6864af6d2e85b08da536c91810216cee663d4c4/drafts/v101--CI-induction-101.pdf) the ordinary and genuine compact induction results are Theorems 1.2.1 and A.2.3. Both concern irreducible smooth cuspidal representations. The coefficient condition and the possibility of a covering degree divisible by $p$ are unchanged.

| Version 70 | Version 101 | Library interpretation |
|---|---|---|
| Definition 2.4 | Definition 2.3.1 | Weak and strict Moy–Prasad groups |
| Lemma 4.7 | Lemma 3.6.1 | The two normalized return maps agree |
| Definition 6.4 | Definition 8.1.2 and (9.1) | Incidence and purity determine the projection on the given representation |
| Proposition 12.1 | Proposition 12.1.1 | Naturality of the evaluated projections under isomorphisms and extra cuts |
| Definition A.2 and Lemma A.3 | Definition A.2.1 and Lemma A.2.2 | A single section on a union of subgroups and the least occurring level |

Import `Langlands.Representation.CuspidalInduction.ProjectorComparison` for the [two comparisons](CuspidalInduction/ProjectorComparison.md). The [genuine projector comparison](CuspidalInduction/SplitProjector.md) identifies averaging over the split image with projection to the specified character of the full preimage. The descending dimension is that of the support on the given representation. The main proof does not require a universal system of idempotents or the sheaf-localization theorem.

The version 101 PDF has SHA-256 `bbdf10f6e17ed5d867205aa253195cf5a43c227961d6b0ef1d96c490b0c40152`.
