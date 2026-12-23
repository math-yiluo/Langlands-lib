# Elimination on sums of products with vanishing orbital integrals

Arthur, *A stable trace formula III*, §5, pp. 71–73, proves Corollary 5.2 by applying Lemma 5.1 at the parabolic components. This module derives a variant of the induction for a multilinear product $p$ on a finite family of blocks. One block $b$ is left intact, so it may contain all the infinite places. The joint kernel of a family of linear forms $R_\delta$ models instability. Taking the family empty gives the unrestricted kernel condition. The construction also applies when one restricts products to a height domain and only has orbital identities on that domain.

## Local hypotheses

Fix a predicate $P$ on the factors and let `products p P` be the span of the resulting products. For a block $v\ne b$, `LocalExpansion` requires a decomposition

$$x=\sum_j \varphi_j(x) a_j$$

on each finite list of local inputs occurring in such products. For each $j$ the output $a_j$ belongs to a subspace $A_j$ which either lies in the required local space $K_v$ or belongs to a specified family of parabolic subspaces. When $\varphi_j(f_v)\ne 0$, changing $f_v$ to any $y\in A_j$ must preserve $P$ on the allowed tuples. Also `PreservesRows` requires every $R_\delta$ evaluated on the product with the replacement $f_v\mapsto\varphi_j(f_v)y$ to be a linear combination of the original orbital forms on products. The coefficients can depend on $y,j,\delta$ and are common to all products. This last condition concerns individual orbital forms and does not require that the replacement descend to the image of $p$.

`RemovePartial` is the implication of Lemma 5.1 (p. 63) for a fixed finite sum away from $v$. For each such partial map $u$ and parabolic subspace $A$, membership of $u(A\cap D_v)$ in the desired subspace $W$ implies membership of $u(A)$ there. Here $D_v$ models the stronger local restriction.

## Proof

`PreservesRows.sum` applies the row identity to a finite sum in the simultaneous kernel. The sum remains in this kernel under each replacement, even if none of the original summands lies in it. In `eliminate_rows` write the input as a finite sum of products. Induct on the remaining blocks other than $b$, keeping the already treated coordinates equal across all summands and in their required spaces. At $v$ the local expansion writes the sum as $\sum_j u_j(a_j)$. The coefficients in $u_j$ are the original coefficients multiplied by $\varphi_j(f_v)$. For $y\in A_j\cap K_v$ apply induction to $u_j(y)$, discarding the predicate on terms of coefficient zero. If $A_j$ is parabolic, use $D_v\subseteq K_v$ and `RemovePartial` to conclude at $a_j$. Otherwise $a_j$ already belongs to $K_v$.

In the base case, only the $b$-coordinate can vary. Linearity in it combines the sum into a single product, to which the assumed restricted result applies. Only membership in the original span is needed for this product.

`eliminate_doubleZero` specializes this to the spaces of §4, p. 45. The span must lie in the two-place space. At an auxiliary place $a\ne b$ one imposes $D_a$ itself and at the other required places at least the superscript-zero condition. Thus the base product lies in `globalDoubleZero` inside the intersection with the joint kernel. The theorem takes the auxiliary place, expansion, local implication and restricted comparison as inputs. In particular it does not assert existence of the geometric expansions or of an auxiliary unit extension.
