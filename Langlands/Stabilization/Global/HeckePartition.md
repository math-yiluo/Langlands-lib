# Partition by radius and Hecke class

Arthur, *The Endoscopic Classification of Representations*, §3.4, pp. 146–147, groups the ordinary discrete spectrum by $(t,c)$ before restricting the sum to parameters in Corollary 3.4.3. `HeckePartitionStatement` formulates the partition of the isotypic parts at this first step. It does not yet assert the vanishing outside parameter labels or the Hilbert direct sum (3.4.4).

For `D : HeckeDiscrete X`, consider the canonical right action and its isotypic parts `D.Parts`. The selection uses the fixed-vector criterion of `TwistedDiscrete.SelectionFixedVectors`. At an admissible set $S$ of finite places, `D.Visible S E` means that the part $E$ has a nonzero vector fixed by the prescribed outside subgroup. There are three hypotheses.

* `CommonNorms` fixes the adelic twist and archimedean spectral norms across all levels.
* `Characters` is an input from the spectral theory of automorphic representations. Each irreducible subrepresentation with nonzero outside fixed vectors has an infinitesimal character and a character of the outside Hecke algebra. The required scalar actions are those of `IsSelectedByInvariants` on the smooth vectors and on the outside fixed vectors, respectively.
* `Full` requires the set of pairs in `HeckeJoint` to contain every pair selecting a nonempty set of isotypic parts. The Satake family attached to each such pair is already part of `HeckeJoint`.

The first conclusion, `Selections`, states that each part is visible at some level, that visibility at a given level is equivalent to selection by a unique pair there, and that on enlarging $S$ the radius stays the same while the Satake family restricts. This expresses the transition law before passing to almost-everywhere equality.

For any map $q$ on global Hecke classes, `Partition q` states that the sets `D.parts q t c` are exhaustive, are disjoint for distinct labels, and are empty at negative radii. It includes `D.Covers q t c` for every label, the local coverage and disjointness needed to recover the trace from the joint selections. In the endoscopic application $q$ is the class map of the chosen embedding. Grouping by $q$ requires no injectivity on the ordinary group's classes.
