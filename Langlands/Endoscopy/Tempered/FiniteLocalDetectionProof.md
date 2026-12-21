# Detection at a finite place of the weak comparison

`finiteLocalDetection` proves `FiniteLocalDetectionStatement` for the `TablePlace` of the given packet table. The presentation, component and tempered hypotheses delimit the application to the weak comparison. As detailed in the statement, the analytic and inducing-packet inputs at that parameter are supplied separately. The proof uses the cofinality of compact open subgroups in the Levi in both cases.

* For a parabolic meeting all components, `FiniteLocal.coverResult` in `FiniteCoverProof` constructs `Detection` by connected Levi descent, restriction of the normalized integral, resolution on sections and Bruhat heredity. The tags are the fixed connected classes.
* When the even orthogonal parabolic lies in the identity component, `FiniteLocal.insideResult` in `FiniteInsideProof` constructs `TwoCoset` by comparing the integrals on zero extensions, proving support and using heredity for the inducing occurrences.

These alternatives are exactly the two disjuncts of `TablePlace.LocalDetection`. The arguments share `FiniteLocalTools` for scalar continuation, separation by the smooth dual and heredity. The construction implements the connected convention of AGIKMS Remark D.2.2 up to the stated earlier inputs. It does not perform the endoscopic comparison or evaluate its proportionality scalar.
