# Two auxiliary places in the sum of local defects

`FibreSumIsolationStatement` isolates the finite calculation in Arthur,
*A stable trace formula III*, §7, (7.10), pp. 107–109, and the passage
to the zero sum in Corollary 7.4, pp. 111–112.

Let $T$ be the finite set of places in the product, $S\subseteq T$ the
places contributing defects, and $D$ the finite fibre. In the application
$A(\delta,v)$ is a local transfer value and $B(\delta,v)$ is the local
defect at the same test. Assume
$$
\sum_{\delta\in D}\sum_{v\in S} B(\delta,v)
       \prod_{w\in T\setminus\{v\}} A(\delta,w)=0 .
$$
Fix $\sigma\in D$ and $v_0\in S$. At two distinct places of $T$ the
values of $A$ vanish for every label in $D$ other than $\sigma$. Assume
that $A(\sigma,v)\ne0$ at all $v\in T$ other than $v_0$.

* If $A(\sigma,v_0)=0$, then $B(\sigma,v_0)=0$.
* If $B(\sigma,v)=e_v A(\sigma,v)$ for $v\in S$ and $A(\sigma,v_0)\ne0$,
  then $\sum_{v\in S} e_v=0$.

This calculation allows arbitrary nonzero normalization of the selected
factors. The global identity and the choice of admissible tests realizing
these conditions are separate inputs.
