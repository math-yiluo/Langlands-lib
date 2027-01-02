# Detecting chambers by finitely many nilradical weights

This finiteness argument is for the common-Levi reduction of AGIKMS v3, §§1.7 and 2.1–2.3. It uses the split matrix coordinates of Appendix A.3 and the weight partition in the normalization of Appendix A.6.

`PreservesGrades` means that all nonzero matrix entries for the subgroup connect equal exponents. This is equivalent to centrality of the cocharacter when the field has a unit with nonzero value under an integer character. One direction compares the two diagonal products. In the other direction the integer character detects equality of exponents on that unit.

Suppose $T$ is a root Levi with the generation and centralizer properties of `SplitLevis`. For a central coordinate $\alpha$ its kernel consists exactly of the cocharacters of the split center that stay central in $T$. Indeed, if $y$ stays central and $\alpha(y)\ne0$, then $\alpha(y)x-\alpha(x)y$ stays central for every split central $x$. Applying the grade criterion to this combination and to $y$ and cancelling $\alpha(y)$ shows that every such $x$ stays central. The joint centralizer condition would imply $T=M$, contradicting the root Levi condition.

By the signed chamber condition, either $\alpha$ or $-\alpha$ occurs in the nilradical of the given chamber. A positive coroot representative remains positive on the intersection with $T$, and the kernel computation gives the required orthogonality for `leviWeights`. Thus every separating Levi contributes a weight. The weight partition detects that weight in the difference of the two nilradical weight sets. Equal sets therefore force zero chamber distance, hence equal chambers. Mapping each chamber to its set of weights gives an injection into the finite power set of the restricted coroots.
