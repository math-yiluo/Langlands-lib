# Specialization on a tame branch

Let $R=K[[t]]$ and let $D$ be its integral closure in a finite extension $L$ of $K((t))$ with tame coordinates $c$. Give $K$ the $R$-algebra structure defined by the constant coefficient. `TameBranchReductionStatement` says that every $R$-algebra map $s:D\to K$ is the constant coefficient in the integral coordinate of $c$.

Let $B$ be a cover algebra, $r:B\to D$ a branch, and $H$ a subgroup fixing the closed point $s\circ r$. For an integral section $q$ of the fixed Weil group, `branchUnits` evaluates its character values via $B\otimes_R R\simeq B$ and $r$. The theorem identifies two ways of specializing these values. Reducing $q$ modulo $t$ and applying `neronEvaluation` gives the same underlying homomorphism as applying `tameResidue` to `branchUnits` character by character. In particular, if a character has constant value $a\in K^\times$ in $L$, its specialization is $a$.

This is a local calculation for the comparison of Néron reduction and the leading term of a torus point. The integral coordinate takes $t$ to a positive power of the parameter, forcing the parameter to vanish under $s$. Evaluation on pure tensors then gives the specialization identity.
