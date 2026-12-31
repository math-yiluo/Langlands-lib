# From ordinary test actions to separation of whole tuples

`dihedralSeparation` proves [DihedralSeparationStatement](DihedralSeparation.md)
assuming the six statements listed there. Let `R` be a packet test on a
connected reductive group with trivial designated central subgroup,
identity twist, identity symmetries and unitary local actions. Then
the first criterion identifies `R.Separates` with pairwise unitary
inequivalence of the representations at each place.

## Local separation

Fix a place $v$, a local test $p$ and a group element $g$. Write $T_{v,a}$
for the integrated action of the representation $\pi_{v,a}$. All labels at
$v$ use the same Haar measure `R.volume v`. Applying `HeckeLocalProductsStatement`
with `HeckeCorrelationStatement` gives **one** test $q$ whose action for
every label $a$ satisfies

$$T_{v,a}(q)=T_{v,a}(p)\,\pi_{v,a}(g)\,T_{v,a}(p)^*.$$

This proves `TestAction.ClosedUnderProducts` for the family. Thus
`DihedralInterpolationStatement` characterizes local separation by pairwise
inequivalence together with nonvanishing of each test action.

The identity symmetries are involutions, so `HeckeSeparationStatement`
gives separation at the identity. Smoothness of the connected reductive
group gives the required local finite type hypothesis, and irreducibility
gives a nonzero space for each label. Hence `HeckeLocalNonzeroStatement`
applied with `HeckeNonzeroStatement` gives, for each $a$, some $p$ with
$T_{v,a}(p)\ne 0$. This discharges the nonvanishing condition.

## Separation of tuples

Choose a separating test at each coordinate of the desired tuple. The
product of the traces is one on that tuple and has a zero factor on any
different tuple.

Conversely, use `Nonempty R.Labels` to fix a reference tuple $e$. Write
$e[v:=a]$ for the tuple obtained by replacing its coordinate at $v$ by
$a$. Take a product test $h$ isolating $e[v:=a]$. Multiply $h_v$ by

$$c=\prod_{w\ne v}\operatorname{tr}T_{w,e_w}(h_w).$$

The integral formula for the action and `operatorTrace_smul` on trace-class
operators give homogeneity of the local trace. Splitting off the $v$ factor
in the product therefore gives

$$\operatorname{tr}T_{v,b}(c h_v)
  =\operatorname{productTrace}(e[v:=b],h)
  =\mathbf 1_{b=a},$$

since the two updated tuples agree exactly when their entries at $v$ agree.
This recovers `R.Separates`, so the local criterion gives the second
equivalence.
