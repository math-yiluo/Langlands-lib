# The upper endpoint under dual exterior translation

`ExteriorUpperBound` is a condition on a multiset $l$ of complex exponents, a segment length $r$, an exterior degree $p$, and two endpoints $u,v$. It requires that every element equal $u$ or have real part at most $\operatorname{Re}(u)-1$. If all elements have real part at most $\operatorname{Re}(u)-1$, it also requires the following properties.

* There is one copy of $u-1$ and all remaining elements have real part at most $\operatorname{Re}(u)-2$.
* The degree satisfies $p\ge r$.
* At $p=r$ the multiset consists of the two length-$r$ strings descending by ones from $u-1$ and $v$.

`DualExteriorUpper` asks for this bound in every degree on the central support after tensoring a block by a dual exterior power with trace shift $c$. In particular the endpoints used in the bound should already include that shift when applying it to a translated pair of strings.

`RealDualExteriorUpper` is a conditional result for an irreducible admissible real discrete-series block $\delta$ of rank two. Assume the length-one bound for $\delta$ with endpoints $u,v$, and `DualExteriorDoubleWall`, which excludes two copies of $u+1/2-1$ from the supported multiset of every centered length-two quotient in every degree. Then every centered length-$(k+1)$ quotient for $k>0$ satisfies the bound with endpoints $u+k/2,v+k/2$. The two assumptions are separate from the induction proved here.

The proof uses `realDualExteriorCuts` and induction on $k$, with the block itself for the singleton and `realSegmentQuotientExistence` supplying longer intermediate quotients. `ExteriorUpperBound.shift` moves each bound by its induction parameter. For the numerical step `ExteriorUpperBound.extend`, write $U$ for the new upper endpoint and $r$ for the shorter length. In the cut with a bottom singleton, that singleton has upper endpoint $U-r$. The head controls the gap below $U$. If $U$ is absent, the head supplies one copy of $U-1$. The bottom singleton lies at least two steps below $U$ for $r\ge2$, and for $r=1$ the double-value exclusion gives the same bound. This reasoning applies even when the head receives more than $r$ exterior degrees.

In the cut with a top singleton, that singleton must itself supply $U-1$ and use at least one degree. Canceling this copy leaves the tail at least two steps below $U$. The inductive bound at its endpoint $U-1$ forces at least $r$ degrees in the tail. At total degree $r+1$ both degree bounds are equalities. Joining the singleton values to the two tail strings gives the claimed multiset by `ExteriorUpperBound.string_succ`.
