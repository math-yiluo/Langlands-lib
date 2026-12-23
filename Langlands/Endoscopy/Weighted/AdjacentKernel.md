# Norms and logarithms in the kernel of adjacent roots

This calculation supplies local inputs to the [period test](WeylPeriod.md)
and the [support test](WeylSupport.md) for the comparison of torus
pairings in Mœglin–Waldspurger I.6.3(13). It uses the same adjacent
$A_2$ blocks as the [pinned products](FoldedComparison.md).

`Adjacent` takes a group $T$ with pairs of simple roots $\alpha,\beta$
valued in $P$ and coroots $a,b$ from $P$. The four Cartan identities
allow products of independent blocks by using a product for $P$. On
writing $r=\alpha(x)$ and $t=\beta(x)$, put
$$C(x)=x^3/(a(r^2t)b(rt^2)).$$
This uses the adjugate of the Cartan matrix, whose determinant is three.
Both roots evaluate to one on $C(x)$, and $C$ acts by cubing on their
common kernel. It commutes with powers and with compatible maps of
root and coroot systems. If $x$ belongs to the kernel and $y^2=x$,
then $C(y)/x$ is a square root of $x$ in the kernel. For a compatible
surjection on ambient groups, applying $C$ to a lift of $x$ lifts
$x^3$ to the kernel upstairs.

`slice` also requires the distinguished unordered coordinate to be one.
Assume the reflection fixes the ambient component on this subgroup
and acts there by permutation of the auxiliary coordinates. For a fixed
element, choose square roots of the auxiliary entries by the same
function at every index, preserving one. They remain fixed. Together
with the kernel calculation this proves `Permutes.norm` under square
surjectivity in the ambient and coefficient groups. `normKernel` uses
this result in both degrees when the point subgroup is stable under
the centralizer and the differential preserves the subgroups.

`Map.fixed_cube` applies the same coordinate argument to a compatible
surjection with the same permutation upstairs and downstairs. Choosing
lifts of cubes in each auxiliary coordinate by a function preserving
one gives a fixed lift of the cube inside the subgroup. For exponential
maps this supplies fixed logarithms of cubes.
