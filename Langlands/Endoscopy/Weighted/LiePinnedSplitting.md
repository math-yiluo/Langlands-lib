# The pinned torus of the rational Lie orbit

`LiePinnedSplitting` compares the torus coordinates of a Lie splitting with the geometric pinning of a diagram. The rational vector is extended to the geometric field. The splitting identifies its stabilizer with the points of a torus over the ground field. We require the Springer representatives to induce the specified Weyl corrections on these points. After conjugation by the splitting element, the points must come from the pinned torus with the prescribed character values.

These data give two consequences needed to interpret the ambient torus action.

* `central` uses the geometric common root kernel theorem `splitRootKernelCenter`. A point killed by the roots has all pinned root values equal to one. Injectivity of the point equivalence for the multiplicative group converts these equalities into character kernel membership. The centre maps to the centre under the base change point equivalence and under inverse conjugation. This supplies the centre comparison for `chart` whenever the orbit factor uses the same splitting identification.
* Over an algebraically closed geometric field, `weightSpace_action` evaluates the ambient action on a pinned weight vector of weight in the root lattice. It specializes `ambientAd_weightSpace` using the pinned point and its value on that weight. The eigenvalue is the ambient coordinate on the image of the weight.

Finally `DiagramPinned.stableToralClass_eq` identifies the stable class of a toral parameter with the rational vectors geometrically conjugate to any rational member. It is the set equality form of `StableToralClassProof.mem_iff_conjugate` and allows the same representatives to be used in the rational orbit sum.
