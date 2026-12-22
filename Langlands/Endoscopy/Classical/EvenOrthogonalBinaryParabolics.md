# Rational parabolics of nonsplit even special orthogonal groups

Let $K$ be a finite extension of $\mathbb Q_p$, and take $m$ hyperbolic pairs with binary summand $\langle 1,-d\rangle$, where $d$ is a nonsquare. This is the nonsplit connected even orthogonal case of AGIKMS, Appendix C.1. The coefficient field for the general linear blocks is $K$.

The matrix group and the special isometry group are identified by `Comparison.specialEquiv`. The general lemma `flag_mem_iff` applies `standardParabolic_P` to test membership by preservation of each specified common space and the optional completion. In the nonsplit case no completion is possible.

`Binary.standardFlags` uses all $m$ single common cuts. Their cocharacters factor through the binary frame by construction, `binary_standard` supplies the common minimal parabolic, and `Separation.commonPoint` distinguishes each cut from all others. The split torus rank bounds the number of simple relative roots by $m$. The recognition argument of `StandardFlagModels` therefore exhausts the standard maximal types.

`Binary.stabilizer_eq` identifies intersections of these stabilizers with the cut flags. Thus `Binary.parabolic_iff` identifies the rational parabolics on points with the conjugates of these flag stabilizers, and `Binary.maximal_iff` identifies the maximal proper ones with conjugates of the single cuts. This includes $m=0$, when the only cut set is empty and the type of single cuts is empty.

`Binary.rationalParabolics` supplies the rational realization with the Levi coordinates of `EvenOrthogonalDynamicModel`. `Binary.normalizedComparison` specializes the connected normalized comparison to this system. For a specified dimension $i+1$, `Binary.commonData` and `Binary.commonComparison` keep the chosen common Levi coordinates directly.
