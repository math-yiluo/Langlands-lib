# Even signed permutations from monomial isometries

The diagonal torus weights in dimension $2n$ are the evaluation maps $t\mapsto t_i$ and their inverses on $(\mathbb C^\times)^n$. `eq_of_weight_sp` proves they separate coordinate indices. To distinguish two evaluations, set one coordinate to $2$ and the others to $1$. To distinguish an evaluation from an inverse evaluation, set all coordinates to $2$.

For $n=m+1$, let $A$ preserve the antidiagonal form $J$ and have determinant one. Suppose each row of $A$ has at most one nonzero entry. `even_signed_support` finds an even signed permutation $p$ with $A_{p(i),i}\ne0$ for every $i$.

A nonzero summand in the determinant expansion gives a permutation $p$ with this support. Its surjectivity and the row condition imply that every entry in column $i$ away from row $p(i)$ vanishes. Write $a_i=A_{p(i),i}$ and $r$ for coordinate reversal. Evaluating $A^tJA=J$ at $(i,r(i))$ leaves just

$$a_i J_{p(i),p(r(i))}a_{r(i)}=1.$$

Consequently $p$ commutes with reversal and $a_i a_{r(i)}=1$. Reversal is fixed-point-free, so the product of all $a_i$ is one. All other determinant summands vanish, leaving the sign of $p$ acting on $1$.

The equivalence `pairCoord` labels coordinates by a pair index and a Boolean. For $p$ commuting with reversal, its images of the first coordinates give the pair indices $\sigma(i)$ and reversal choices $\varepsilon(i)$. Injectivity of $p$ and disjointness of the two halves imply that $\sigma$ is injective, hence a permutation. Thus $p$ is `signedPerm .sp σ ε`. By `sign_signedPerm_sp` its sign is $(-1)$ to the number of reversed pairs. An odd count contradicts the determinant-one hypothesis.
