# One distribution for the two matching equations

`principalRowChecks` proves `PrincipalRowChecksStatement`. First apply
`rowChecks` to a difference indexed by a disjoint sum. Splitting the sum
and moving the negative part to the other side gives equality of the two
weighted sums on every test.

Choose a threshold beyond which the three families of checks exist for all
indices $i$. At each such $n,i$, form the distribution

$$V_{n,i}=\sum_t a_t B_{j_t}.$$

The first equality just proved gives $R_{n,i}(x)=\sum_t a_t A_{j_t}(x)$,
which equals $V_{n,i}(v)$ for a first Lie match $(x,v)$. The last equality
gives $D_{n,i}(y)=\sum_u b_u C_{w_u}(y)$. For a second Lie match $(v,y)$
this becomes $\sum_u b_u B'_{w_u}(v)$, which the middle equality identifies
with $V_{n,i}(v)$. Take $V_{n,i}=0$ before the threshold.

Set $U_{n,i}=s q_n V_{n,i}$. For each first match intersect the threshold
condition with the eventual twisted chart identity for $x$. For each second
match do the same with the ordinary chart identity for $sy$. Linearity
moves $s$ through $D_{n,i}$, giving the same scalar on both sides.
