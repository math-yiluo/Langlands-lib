# The support criterion for multiplicity one in Jacquet modules of products

This file defines support matrices (`IsKPSupportMatrix`) and states
`KPJacquetInductionSupportCriterionStatement`, the support form of the coordinate geometric
lemma. It states the proposition and does not prove it.

The criterion is one of two inputs to Kaplan, Lapid and Zou, Lemma 5.8
(`KPProductMultiplicityOneStatement`). Its conclusion is the hypothesis of
`KPInductionSocleCosocleOfJacquetMultiplicityOneStatement` (module
`KPInductionSocleCosocleStatement`), which passes from multiplicity one in a Jacquet module to
a unique irreducible subrepresentation or quotient. The tail condition of Lemma 5.8 forces
every support matrix to be diagonal, so the two inputs together imply the lemma.

## Support matrices

Fix the covers \(G_s=(K_s)\cdot\mathrm{determinantTwist}(H,c)\) of \(\mathrm{GL}_s(F)\), with
local split data `D s` and a faithful coefficient character `ε`, as in `KPWeakCuspidalSupport`.
Let \(B\) be a block shape of \(r\) with \(k\) blocks, and \(\pi_i\) a genuine representation of
\(G_{B.size\,i}\) for each block \(i\). A *support matrix* of \(\pi\) is a \(k\times k\) matrix
\(P\) of multisets of weak equivalence classes (`KPWeakClass`) with three properties:

1. for every column \(j\), the column sum \(\sum_i P_{ij}\) is a weak cuspidal support of
   \(\pi_j\) (`IsKPWeakCuspidalSupport`);
2. for every row \(i\), the row sum \(\sum_j P_{ij}\) is a weak cuspidal support of \(\pi_i\);
3. for every row \(i\) and every column \(j_0\), let \(b\) be the total size of the head
   \(\sum_{j\le j_0}P_{ij}\) and \(t\) that of the tail \(\sum_{j>j_0}P_{ij}\). If \(b,t>0\),
   then the normalized Jacquet module of \(\pi_i\) along the composition \((b,t)\) has a
   subquotient \(\sigma\) that is a metaplectic tensor product \((\sigma_1\otimes\sigma_2)_\omega\)
   (`IsGenuineMetaplecticTensorProduct`) of irreducible \(\sigma_1\) and \(\sigma_2\). The head is a
   weak cuspidal support of \(\sigma_1\) and the tail one of \(\sigma_2\).

The *total size* of a multiset of classes is the sum of the sizes \(s\) of its members,
`(M.map Sigma.fst).sum`. The equation \(b+t=r_i\) is part of the data of the composition
\((b,t)\).

### Origin

The coordinate version of the geometric lemma (Zelevinsky, §1.6; Mínguez, §2; Kaplan, Lapid
and Zou, after Proposition 5.7) says the following. The semisimplified Jacquet module along
\(B\) of \(i_B(\pi_1\otimes\cdots\otimes\pi_k)_\omega\) is a sum over \(k\times k\) matrices
\(b\) of natural numbers whose \(i\)-th row sum and \(i\)-th column sum are both \(r_i\). The term
for \(b\) is built from irreducible subquotients \(\sigma_{i1}\otimes\cdots\otimes\sigma_{ik}\) of
the Jacquet module of \(\pi_i\) along \((b_{i1},\dots,b_{ik})\). Its \(j\)-th factor is induced
from \(\sigma_{1j}\otimes\cdots\otimes\sigma_{kj}\).

Suppose \(\pi_1\otimes\cdots\otimes\pi_k\) occurs in such a term. Then the weak cuspidal
supports \(P_{ij}=\mathrm{WCusp}(\sigma_{ij})\) form a support matrix:

* the column sums are cuspidal supports of the \(\pi_j\), by the compatibility of cuspidal support
  with induction;
* the row sums are cuspidal supports of the \(\pi_i\), by its compatibility with Jacquet modules;
* condition 3 follows by transitivity of Jacquet modules, splitting the composition of \(r_i\)
  after its \(j_0\)-th part.

Condition 3 is only required for splits into two blocks, which is the form used in Lemma 5.8.
The same holds for the Jacquet module along \(B\) of the opposite induction \(\bar i_B\). It is
the product of the \(\pi_i\) in the reversed order (Kaplan, Lapid and Zou, Proposition 5.2(3)),
and its coordinate version has terms of the same form, with the same conditions on \(P\).

## The support criterion

`KPJacquetInductionSupportCriterionStatement` takes the Kazhdan–Patterson covers and the data of
`KPProductMultiplicityOneStatement`: irreducible genuine \(\pi_i\), a map of extensions `m`, a
character \(\omega\) of the centre of \(G_r\), and \(\tau\) with
`IsGenuineMetaplecticTensorProduct … π ω τ`. It assumes that every support matrix \(P\) of
\(\pi\) is diagonal, i.e. \(P_{ij}=0\) for \(i\ne j\). It concludes that \(\tau\) occurs with
Jordan–Hölder multiplicity one (`HasJordanHolderMultiplicity … 1`) in two Jacquet modules
along \(B\) (`kpNormalizedJacquet`):

* that of the normalized induction \(i_B(\tau)\) (`kpNormalizedInduction`);
* that of the opposite normalized induction \(\bar i_B(\tau)\) (`kpOppositeNormalizedInduction`).

By the origin above, every term of either coordinate geometric lemma containing \(\tau\) has a
diagonal support matrix. Its entries \(b_{ij}\), \(i\ne j\), are then zero, since a nonzero
\(b_{ij}\) gives a nonempty support. The only such term is \(\tau\) itself, once. This is the
argument of Mínguez, Proposition 2.1, which Kaplan, Lapid and Zou follow.

## Sources

* E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023): §5.2, Proposition 5.2(3), p. 1069; §5.5, Proposition 5.7 (the geometric lemma) and
  the paragraph after it on the coordinate version, p. 1070; Lemma 5.8, pp. 1070–1071.
* A. Mínguez, *Sur l'irréductibilité d'une induite parabolique*, J. Reine Angew. Math. 629
  (2009), §2: the coordinate geometric lemma and Proposition 2.1. Registered source
  `minguez-2009-irreductibilite-induite`.
* A. V. Zelevinsky, *Induced representations of reductive p-adic groups. II*, Ann. Sci. École
  Norm. Sup. (4) 13 (1980), §1.6 (the coordinate form of the geometric lemma), pp. 171–172.
