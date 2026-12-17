# Stable subtraction and compatible normalizations

## Recursion

For the trivial Levi datum, let $s$ range over the **proper** induced elliptic parameters for an ambient $H$ and a fixed Levi $M$. The coefficient of the identity lift is one. Isolating its term gives

$$
 S_M^H(b)=J_M^{H,1}(b)-\sum_{s\ne1}
 [Z(\widehat H_s')^\Gamma:Z(\widehat H)^\Gamma]^{-1} S_M^{H_s'}(b).
$$

`Langlands.Endoscopy.Weighted.StableTower α` records the data needed for this recursion. In the application a node $i$ records an ambient group, Levi and parameter, `dim i` is the ambient dimension, and `proper i` is the finite type of the proper parameters. The function `child i` gives the next node. Two parameters can contribute separately even when their children agree. `decrease` demands strictly smaller dimension at each child. This is the role of proper endoscopy in the termination argument. Global, partial adelic and local trivial-character values can be supplied as different functions `J : α → ℂ`.

`index i s` is a nonzero natural number. `ofCenters` takes the actual subgroups $Z_i$ in a common commutative group and requires the inclusion of $Z_i$ into the child subgroup and finite relative index. It computes the denominator as `(Z i).relIndex (Z (child i s))`, which counts cosets in the child subgroup. The application must establish the parameter enumeration, fixed centers and all the dimensional, containment and finiteness hypotheses. They do not follow simply from having a recursion on natural numbers.

`stable` is defined by well-founded recursion. `stable_eq` unfolds one step. `trivial_expansion` adds the sum back to recover $J$ with the identity term included. For an empty type of proper parameters `stable_leaf` evaluates the empty sum, giving $S=J$.

## Comparison

`Matches` fixes a relation $R$ between nodes of two towers and a complex factor $a(i,j)$. For each related pair it requires a bijection on proper parameters, preservation of the index, related children and the same factor at those children. The relation need not come from a bijection between the entire sets of nodes.

`TransportStatement` says that if $J(i)=a(i,j)K(j)$ for all related pairs, the recursively defined values satisfy the same identity. The intended argument is induction on the dimension on the first side, reindexing the finite sum at each related pair and factoring out the common scalar. This module states that implication. Taking $a=1$ compares equal values. A singleton partial adelic comparison with full decomposition group instead uses the common degree factor $[k_v:k_0]^{\dim\mathfrak a_M^H}$ from the relative weights. Its compatibility through the recursion requires the dimension equality, matching centers and parameter bijections in that setting.

## Source

C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, `halleck-dube-2611-26750-v1`, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`, Definition 15.15 and equation (15.3.1) on p. 143 with the termination argument on p. 144, Definition 16.5 on p. 152, Definition 16.9 and Remarks 16.10–11 on p. 153. The general transport implication abstracts the common factor argument in those remarks.
