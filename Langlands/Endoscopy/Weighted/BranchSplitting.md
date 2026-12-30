# Separating marked and unmarked branch data

The geometric points of a restricted product are indexed by branches, whereas
disc gluing uses a finite set of marked points and Picard labels away from
those points. `BranchSplitting` isolates the set-theoretic comparison. It takes
a bijection from closed points to branches and local equivalences with the
chosen marked data or, off the marks, the local label groups. At an unmarked
closed point the label is required to be the identity exactly at the prescribed
origin. A branch can have a predicate for the origin even when the origin
does not belong to the branch space.

`BranchSplitting.equiv` identifies tuples supported on finitely many branches
with pairs of marked tuples and `awayClasses`. The labels extend by the identity
on marks and nonclosed points. Their support lies in the image in the space of
the inverse image under the indexing bijection of the original finite support.
For injectivity one recovers every branch from its appropriate coordinate.
For surjectivity one applies the local inverses, then reindexes. The support
lies over the union of the marks and the finite set supporting the away class.
The lemma `away_ext` allows comparison of two such classes by testing only
unmarked closed points.
