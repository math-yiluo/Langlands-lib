# Section coordinates for global rigid extensions

In the setting of T. Kaletha, *Global rigid inner forms* (2018), §3.6,
let $E$ be a profinite extension of $\Gamma$ by $A=P(\bar F)$ with the
given action. Write $i$ for the inclusion and $q$ for the projection.
`GlobalSection` gives the following description of the extension class.

A continuous section of the quotient by the closed kernel of $q$ exists
by `ProfiniteCohomology.exists_continuous_section`. The induced bijection
from this quotient to $\Gamma$ is a homeomorphism by compactness and
Hausdorffness. Composing with its inverse yields a continuous section
$s$ of $q$ taking the identity to the identity.

The band coordinate $p(x)$ is determined by $x=i(p(x))s(q(x))$.
`PExtension.liftDifference` gives this function and its continuity.
`factorSet` is the continuous normalized cocycle
$c(\sigma,\tau)=p(s(\sigma)s(\tau))$. The cocycle identity follows by
applying the injective inclusion $i$ and using conjugation in $E$.
The same computation gives `coord_mul`, the formula
$$
p(xy)=p(x)\,q(x)(p(y))\,c(q(x),q(y)).
$$

`PExtension.toClass` takes the class of this cocycle. The uniqueness
of the class represented by an extension shows that any section gives
this class. Conversely the extension constructed from a class has that
class by `BandH2.toClass_extension`. Transporting a section along an
isomorphism fixing $A$ and $\Gamma$ preserves its factor set. Together
with the comparison in `GerbeComparison`, this proves that two
extensions give the same class exactly when such an isomorphism exists.
