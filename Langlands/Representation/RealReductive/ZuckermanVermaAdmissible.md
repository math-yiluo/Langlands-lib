# Admissibility and the partition sum for lowest Verma cohomology

Fix a compact Cartan and a regular element $X_0$ in it. Use its complexification
inside the compact Lie algebra as the relative subalgebra. For a connected
ambient group, `groupAction_admissible` proves admissibility of every degree of
Zuckerman cohomology whenever all Cartan weight spaces of the coefficient module
are finite-dimensional. In particular `lowestVermaModule_admissible` applies
for the lowest Verma module formed from the positive system $P$ of $X_0$ and
any parameter $\lambda$.

The proof uses the compact test for admissibility. For a finite-dimensional test
module $E$, choose a weight basis and use a root basis of the quotient of the
compact Lie algebra by the Cartan. Evaluation on the first basis expresses Hom
weight spaces as finite products of coefficient weight spaces. Evaluation on
wedges from the second basis gives finite-dimensional relative cochain spaces.
The intertwiner calculation for cohomology then proves finite multiplicity.
The Verma case uses the partition formula for its restricted weights.

For a specified weight basis of $E$ with weights $\beta_j$, assume that the
relative cohomology with coefficients in the maps from $E$ to the Verma module
vanishes outside degree $q$. Write $C$ for the set of **all** compact roots.
The theorem `signed_multiplicity_eq_partitions` identifies $(-1)^q$ times the
compact intertwiner dimension in degree $q$ with

$$
\sum_j \sum_{S\subseteq C} (-1)^{|S|}
  p_P\left(\beta_j-(\lambda+\rho_P)+\sum_{a\in S}a\right),
$$

where $p_P$ counts multiset partitions into positive roots. The inner sum is
`alternatingPartitions`. The proof substitutes the Verma weight formula into
the signed multiplicity formula, interchanges the sums, and reindexes subsets
of a quotient basis by their roots. Injectivity of the root labels ensures that
this preserves cardinality and counts every subset exactly once.
