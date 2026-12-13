# Partition of the selected product by power-class tails

`KPSelectedEulerPartitionStatement` fixes a number field \(K\), a positive integer \(n\) such that \(K\) contains a primitive \(n\)-th root of unity, and the coordinates given by all infinite places and a finite set \(S\) of finite places. At each place in \(S\) it assumes additive Haar measure assigning mass one to the completed integers. A label chooses at each coordinate either the closed norm unit ball or the portion of a single coset of the \(n\)-th-power subgroup with norm strictly greater than one. The set of labels is finite. The rectangles formed from chosen representatives are measurable, pairwise disjoint, and cover the product of the completions.

An element of norm greater than one is nonzero and therefore defines a unique class in the local power quotient. This gives existence and uniqueness of the coordinate labels and hence of the rectangle containing each point. At infinity `finite_unitsModPow_infinitePlace` gives finiteness by the sign index. At a finite place `localPowers_finiteIndex` gives it directly, even without the primitive root hypothesis. The local coordinate measure theorem gives measurability.

This partition combines the power-class decompositions of Kazhdan and Patterson, *Metaplectic forms*, § I.2, pp. 64–66, and § I.6, Lemma I.6.2, pp. 102–103, over a finite set of coordinates.
