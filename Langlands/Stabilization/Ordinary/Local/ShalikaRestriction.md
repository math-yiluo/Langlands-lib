# Restricting Shalika representatives to a smaller set of classes

`ShalikaRestrictionStatement` uses the distribution form of ordinary Shalika germs from `Langlands.Stabilization.Local.Weighted.Germs`. Let $A$ be an orbital test quotient and $p$ a parameter on the regular indices with values in a topological space. Write $L_D$ for the dual of the local test quotient at a parameter set $D$, realized in the dual of $A.Q$.

Suppose $D\subseteq C$ and the local test quotient at $C$ is finite dimensional. Let $g,h$ be Shalika representatives at $C,D$ respectively. The quotient at $D$ is finite dimensional too. The map $g$ fixes every distribution in `supportedOn A p D`, the sum of the local duals at the individual points of $D$. Moreover $g=h$ eventually on `nearClasses A p D`. In particular, taking $D=C$ gives independence of the choice of representative as a distribution-valued germ.

For a family $s$ of finite rows satisfying `StableCutoffs A s p D`, a single neighborhood $U$ of $D$ works as follows.

* On every distribution supported on $U$ in the same sense, $g$ and $h$ agree, their value lies in $L_D$, and they send stable distributions there to stable distributions.
* At every index with parameter in $U$ the two maps agree on the ordinary evaluation and on the stable row. The common value on the latter lies in $L_D\cap\mathrm{stableDual}(A,s)$.

The second conclusion applies to finite-place orbital trace parameters with compact $D$ under the hypotheses of `TraceStableRowsStatement`. The abstract statement needs neither compactness nor a finite set of parameters. It derives a compatibility used when comparing diagonal coefficients locally at individual classes as in Arthur, *A stable trace formula III*, §3, pp. 33 and 37–38. It concerns the ordinary Shalika germ, including its values on stable rows. It does not assert a weighted expansion.
