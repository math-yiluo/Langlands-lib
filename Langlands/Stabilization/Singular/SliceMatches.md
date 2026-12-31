# Matching joint tests one coordinate at a time

Let $X_i,Y_i$ be two finite families of nonempty locally compact Hausdorff spaces, with complex functionals $d_i,e_i$ continuous and linear on each fixed compact support. Fix product functionals $W,V$ for these two families in the sense of `IsProductFunctional`.

The space $Z=\prod_i(X_i\sqcup Y_i)$ contains a clopen part for each subset of the indices, with $Y_i$ in the indicated positions and $X_i$ elsewhere. A step `SliceMatchStep` starts with a subset and a continuous compactly supported test $a$ on $Z$. It adds a fresh index $i$, replacing $a$ by another continuous compactly supported test $b$ on $Z$. It requires the local equation
$$
d_i(x\mapsto a(z[i:=\mathrm{inl}(x)]))=e_i(y\mapsto b(z[i:=\mathrm{inr}(y)]))
$$
for every $z\in Z$. Tests on the individual parts can be viewed on $Z$ by zero extension.

`HasSliceMatches` requires a finite chain of such steps from the empty subset to the full one. The source test $f$ is the restriction of the initial test to the all-source part, and the target test $g$ is the restriction of the final test to the all-target part. The initial test is required to be continuous and compactly supported even in the case of a chain of length zero. `SliceMatchesStatement` concludes $W(f)=V(g)$.

This provides a derived analytic comparison for the passage from local equations to Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3, pp. 392–393, equation (9.3.1). The existence of tests realizing the local correspondences for the indicated families is a separate issue.
