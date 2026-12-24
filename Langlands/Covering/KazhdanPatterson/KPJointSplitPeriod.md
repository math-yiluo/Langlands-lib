# Periodization on the norm-one split torus

Let $Z$ be the diagonal subgroup of the determinant norm-one adelic group
and $\Lambda$ its rational subgroup. The equivalence `rationalDiagonalEquiv`
identifies ordered pairs in $(F^\times)^2$ with $\Lambda$. Surjectivity
uses `mem_rationalDiagonal_iff`. Injectivity follows by reading both idèles
and using injectivity of the field embedding into the adèles.

For a continuous compactly supported function $u$ on $Z$, `splitPeriodization`
is a continuous compactly supported function on $\Lambda\backslash Z$.
Its value at $[z]$ is
$$\sum_{s\in(F^\times)^2}u(\operatorname{diag}(s)z).$$
The proof takes the identity row of `twistedQuotientKernel` with trivial
twist, using discreteness of the rational subgroup to apply continuity and
finite support of the kernel terms. The support downstairs lies in the
image of the compact support upstairs.

At the identity, `splitPeriodization_one` separates the sum into regular
pairs and scalar matrices. The two indices split according to injectivity
of the map from the two-element set to $F^\times$. Every noninjective map
here is constant, indexed uniquely by its value. Finite support justifies
splitting the sum. This specialization serves to include scalar arguments
when periodizing the split Abel transform.
