# Lifting a highest weight vector by one coordinate

`HighestStep.realSegmentHighestStep` gives an elementary tensor construction for use on duals of modules admitting a Borel eigenfunctional. Let $E_{ij}$ be complex linear operators on $W$ satisfying the matrix unit Lie brackets. Suppose $x$ has diagonal weight $\mu$ and is killed by the strictly upper triangular units. Fix $k$ and assume
$$
d_i=\mu_i-\mu_k+k-i-1\ne 0\qquad(i<k).
$$
Set $y_i=0$ for $i>k$, $y_k=x$ and, in descending order,
$$
y_i=-d_i^{-1}\sum_{l>i}E_{li}y_l\qquad(i<k).
$$
The conclusion `StepEquations` asserts that $y_i$ has weight $\mu+\epsilon_k-\epsilon_i$ and $E_{ab}y_i=-\delta_{ai}y_b$ for $a<b$. These are the coordinate equations for a highest vector of weight $\mu+\epsilon_k$ in the tensor product with the defining representation. Its $k$-th coefficient is $x$, so it is nonzero whenever $x$ is nonzero.

## Derivation from the bracket relations

`step_sum` writes the recursion for every $i$ by replacing $d_i$ by $d_i+\delta_{ik}$, which vanishes at $k$. In descending induction the diagonal equation follows by commuting $E_{aa}$ through each summand. For $a<b$, commuting $E_{ab}$ through the sum cancels the terms at $l=a,b$ when $i<a$. For $a<i$, a possible contribution $E_{ai}y_b$ with $i<b$ vanishes by induction.

When $a=i<b$, the commutator contributes $E_{ii}y_b-\sum_{l>i} E_{lb}y_l$. In `tail_sum` the terms with $i<l<b$ are all $-y_b$, the term with $l=b$ is given by the diagonal equation, and the remaining terms by `step_sum` at $b$. Their total is $(\mu_k+i-k+1)y_b$. Hence the commutator contributes $d_i y_b$ when $i<k$, as required. The boundary cases $i\ge k$ follow directly from the definition and the hypotheses on $x$.
