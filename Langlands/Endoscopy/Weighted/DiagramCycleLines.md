# Root vectors of a split pinning

The signed restricted root calculation for Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3, needs the action on the actual tangent spaces of the split group. This construction realizes the Lie ring conditions of `DiagramCycleRaise` in those spaces.

For a split pinning of an affine group over a field, `line` is the weight space of a root with zero removed. The root datum identifies the roots with nonzero weights occurring in the Lie algebra. Choose `vector` on each such line, using the specified pinning on simple roots. Every member of the full weight space is a scalar multiple of any given nonzero member, by its dimension one.

When the group is locally of finite type and the field has characteristic zero, `raising` uses these vectors and punctured lines. If $a+b$ is a root, `bracket_vector` sends any nonzero vector of weight $b$ to a nonzero vector of weight $a+b$ by left bracket with $X_a$. Weight addition gives the weight. Nonvanishing for the chosen vectors follows from `Facet.SplitPinning.opposite_bracket` and `Facet.SplitPinning.lie_ne_zero`, then extends by scaling. When the sum is neither zero nor a root, weight addition forces the bracket to vanish.

Finally `opposite_test` gives $[[X_a,X_{-a}],X_a]=dX_a$ for some $d\ne0$. Indeed the first bracket is a nonzero multiple of the coroot tangent, which acts on the root line with eigenvalue two. This is the test for transferring a scalar action to the opposite root line.
