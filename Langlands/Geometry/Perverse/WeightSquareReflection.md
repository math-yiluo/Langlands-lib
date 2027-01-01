# Detecting an upper weight bound on a tensor square

`WeightAmplification.reflectSquare` proves a converse to the tensor weight estimate for a mixed Weil complex $K$ with a given upper bound. If $K\otimes K$ has weights at most $2v$, then $K$ has weights at most $v$. This argument supplies the internal tensor step in recovering a weight bound from the external square.

For a lisse sheaf $F$, each stalk eigenvalue $\alpha$ contributes $\alpha^2$ to its tensor square. Taking the nonnegative square root gives the desired estimate, and the mixedness hypothesis turns the stalk estimates into the weight bound.

When the cohomology sheaves are lisse, induct on the cohomological range, using a truncation triangle $A\to K\to Z\to A[1]$ with $Z=F[-d]$ in top degree $d$. The tensor amplitude bound and exactness identify degree $2d$ of the square with $F\otimes F$. The sheaf result gives the bound $v+d$ on $F$ and hence $v$ on $Z$.

For $w\ge v$, suppose $K$ has bound $w+1$. Inverse rotation gives this bound for $A$ as well. Tensor the triangle first with $K$ and then with $A$, using symmetry in between. Each inverse rotation takes the last term with a shift by $-1$, so the bounds $v+w+1$ on the last terms give bounds $2w$ on $A\otimes K$ and $A\otimes A$. Induction gives bound $w$ on $A$, hence on $K$. Repeating this improvement from $v+n$ for a sufficiently large natural number $n$ proves the claim.

Finally `pullWeilTensor` transports the square through pullback. Noetherian induction applies the lisse argument on a dense open and treats its reduced closed complement recursively. Open and closed gluing proves the result, with the empty open handling the initial passage to the reduction.
