# Indexing the two branches of a singleton contour move

Each interval carries the label of its common inducing representation and a
positive length. The first interval in the contour move is a singleton. The
list of intervals before that singleton can be held fixed separately.

In the stationary branch the singleton is inserted among the remaining
intervals, and its insertion position is marked. In the residue branch it is
joined to a marked interval with the same label, increasing its length by one.
`singletonContourMoveEquiv` maps these two sets of contributions to interval
lists with a marked interval. If the mark has length one, remove the marked
interval to recover the moved singleton and its insertion position. If the
mark has length greater than one, split off the singleton of that label to
recover the interval before the join.

Both operations preserve the multiset of labels with one copy per position.
The equivalence thus restricts to contributions with a fixed inducing
multiset. This is the bijection used to collect the stationary and residue
integrals in the descending step of the interval expansion.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section III.6, pp. 663–664 (PDF pp. 60–61), the reindexing after the contour
shift and the descending induction.
