# A highest vector for the twisted compact Levi action

`VoganThetaParabolic.modelInclusion` embeds the complex compact Levi Lie algebra in the complex Lie algebra of the connected compact model. The Cartan lift `liftOne` maps under this inclusion to the ordinary real Cartan inclusion $Y\mapsto 1\otimes Y$. Consequently the lifts commute, and bracketing a root vector with a lift acts by the corresponding root value.

For the Cartan and regular direction $U$ of `VoganBottomCartan`, `IsTransferHighest` asks for a nonzero vector of a given joint weight under `transferLie` on these lifts. It must be killed by every compact Levi element whose image lies in a positive root space of the model.

`exists_transferHighest` uses the following finite-dimensional argument. Commuting operators have a simultaneous eigenvector, and a linear functional taking value one on this vector gives its weight as a real-linear form on the Cartan. Among all joint weights, their values on $U$ form a finite set since they are eigenvalues of a single operator. Maximize the imaginary part. If a positive root operator acts nontrivially on the chosen vector, the bracket identity produces a nonzero simultaneous eigenvector of weight shifted by the root. Its imaginary part at $U$ is strictly larger, a contradiction. This internal construction uses the determinant-twisted action throughout.
