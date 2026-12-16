# Complementary roots for an endoscopic subsystem

This is a root datum formulation of the invariance calculation in Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Publ. Math. IHÉS 111 (2010), Lemma 1.10.2 and §1.10.3, pp. 20–21.

`Langlands.Ngo.IsRootSubdatum G H` requires equality of the integral pairings on the common character and cocharacter groups and inclusion of all root and coroot **pairs** of $H$ in those of $G$. The labels of the two root sets may differ. The condition ensures that the reflection attached to a root of $H$ acts on characters by the corresponding ambient reflection. In particular, in `Langlands.Ngo.ComplementaryRootsStatement` the first conclusion lifts each individual Weyl action on the character group.

Suppose the root sets are finite and the ambient root datum is reduced. `Langlands.Ngo.IsComplementaryHalf G H S` says that the complement $\Phi_G\setminus\Phi_H$ is the disjoint union of $S$ and $-S$. The statement asserts that such a choice exists. For every choice and any additive map $f$ from the character group into a commutative ring $A$, put $R_S=\prod_{x\in S} f(x)$. Then

* $\prod_{x\in S} f(wx)=R_S$ for every $w\in W_H$.
* Another choice $T$ gives $R_T=R_S$ or $R_T=-R_S$.
* The full products satisfy $\prod_{\alpha\in\Phi_G} f(\alpha)=(\prod_{\beta\in\Phi_H} f(\beta))(-1)^{|S|}R_S^2$.

The source uses the additive map $\alpha\mapsto d\alpha$ into the coordinate ring of the toral Lie algebra. The more general form separates the sign calculation on the integral lattice from that choice of ring. For a generating reflection of $H$, reducedness excludes a complementary root sent to its negative. On two opposite pairs exchanged by this reflection the sign changes occur together. The factorization uses both signs of each root of $S$. It remains meaningful if the ring has zero divisors or some root forms vanish.

Specializing to toral functions, descending to twisted bases and interpreting vanishing as a divisor require additional constructions. This statement concerns the lattice and products alone.
