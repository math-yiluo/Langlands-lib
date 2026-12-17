# Proof of specialization on a tame branch

Let $R=K[[t]]$ and let $D$ be the integral closure of $R$ in $L$. Fix tame coordinates $c$ as in `TameBranchReductionStatement` and give $K$ the $R$-algebra structure defined by the constant coefficient.

In the proof of `tameBranchReduction`, `branch_integer_base` identifies the base map $R\to D$ in the integral coordinate with `expand`, the substitution $t\mapsto u^n$ for $n=[L:K((t))]$. This follows by embedding in Laurent series and applying `c.integer_map` and `c.base_map`.

For `branch_residue_unique`, transport an $R$-algebra map $s:D\to K$ to a ring map $P:K[[u]]\to K$. Its composite with expansion is the base residue map, since $s$ is a map over the base disc. Thus $P(u)^n=0$, so $P(u)=0$ in the field $K$. Expansion fixes constants, and hence so does $P$. Writing a series as $u$ times its shift plus the constant term shows that $P$ takes the constant coefficient. This determines $s$ without any continuity assumption.

Now fix a branch $r:B\to D$ for which $p=s\circ r$ is fixed by $H$. The lemma `reduce_tensor` proves that specializing the second tensor factor and then applying the branch point agrees with applying $p$ after the tensor unit isomorphism. On $b\otimes a$ the two sides both give the product of $p(b)$ with the image of $a$. Additivity extends this to all tensors. Apply this identity to each character value of an integral section $q$ and use the formula for $s$. By extensionality of units and homomorphisms, the underlying homomorphism of `neronEvaluation` on the reduction of $q$ is the composite of `branchUnits` on $q$ with `tameResidue c`.

Finally, if the field value equals a constant, injectivity of the inclusion $D\subset L$ identifies the integral value with the image of that same constant. Commutation of $s$ with the base map gives the asserted specialization.
