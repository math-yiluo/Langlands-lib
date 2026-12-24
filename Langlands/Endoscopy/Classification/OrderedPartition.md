# Partition of contributing rational classes for ordered Jacquet transfer

`PacketTable.Transfers.OrderedPartitionStatement` derives the vector
identities of [OrderedWeights](OrderedWeights.md) from partitions of
rational classes at the central translates. The comparison uses both
ordered factors at once.

Hiraga, *On functoriality of Zelevinski involutions*, Theorem 5.6,
pp. 1641–1642, compares orbital sums at large central powers. For the
relative factor comparison see Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.2.1–2 and I.3.3, pp. 28–33 and
60. The partition criterion here is an internal sufficient condition.
It takes the class correspondences and the normalization at the translated
points as data.

## Contributing lists

`Cut.Slice` specifies a level \(K\), translate \(b\) and point \(h\).
For a Levi inclusion \(i\) put \(S=i^{-1}(K)h\). A `ClassList` records a
finite list of terms, a predicate selecting the active indices, and the
coefficients. For measured rows the coefficients are the weights divided
by the discriminant multipliers. A Levi term is active if its orbit meets
\(S\), and a group term if its orbit meets \(i(bS)\). An ordered pair
is active when both terms are active. Its coefficient is the product
of their coefficients. All partitions are on indices, so separate
occurrences of a repeated representative remain distinct.

## Partitions on a cut

`OrderedCuts.ClassDescent` uses the same measured presentations, central
elements, units \(\chi_z\), finitely supported coefficient families
\(c_{z,n,\delta}\), component conditions, compactness and eventual
strictness as `WeightDescent`. At each required power \(n\) and group
row \(\delta\) it asks for the following class data.

* On the source, the pieces are indexed by \((z,\gamma)\) with \(z\)
  a Weyl index and \(\gamma\) in the support of \(c_{z,n,\delta}\).
  `SourcePartition` gives a bijection from the disjoint union of the
  active Levi lists onto the active group list. Each matched pair must
  satisfy `Descent.Corresponds`, including its centralizer measures.
  `ClassList.Factors` realizes the active coefficients as nonzero factors
  of bifactors over the given local field. It requires the root and pairing
  restrictions of [LeviBifactor](../SimultaneousTransfer/LeviBifactor.md)
  on each piece. In each nonempty piece, one ambient coefficient must
  equal the corresponding Levi coefficient multiplied by
  \(\chi_z^n c_{z,n,\delta}(\gamma)\).
* On the target, fix \(z\). `TargetPartition` gives a bijection from
  the disjoint union over the same support in \(\gamma\) of active
  Levi **pairs** onto the active group pairs. Each coordinate must
  satisfy `Descent.Corresponds`. The ambient product of coefficients
  must equal the Levi product multiplied by \(c_{z,n,\delta}(\gamma)\).

Assuming `LeviBifactorStatement`, these conditions imply `WeightDescent`
at the same cut. No separate source and target choices of the family
\(c\) are allowed. The existence of the partitions, the comparison of
root and pairing data, and the stated central power law at the base
points remain hypotheses.
