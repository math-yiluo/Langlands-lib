# Translation of the rational stabilizer quotient

`adelicOrbit` proves `AdelicOrbitStatement`. Apply `conjugateDescent` with
the adele ring, which is nontrivial by injectivity of the diagonal field
map. Evaluating its conclusion at the original conjugator $g$ proves that
$gD_Xg^{-1}$ lies in $D_Y$. The same argument for $g^{-1}$ gives equality.

For conjugate discrete subgroups $D,E$ of a second countable topological
group, left multiplication by $g$ and by $g^{-1}$ descend to mutually inverse
measurable maps on the left quotients. Given a Borel fundamental domain $T$
for $E$, the preimage of $T$ under $x\mapsto gx$ is one for $D$. Indeed,
the unique element $b$ with $bgx\in T$ corresponds to $a=g^{-1}bg$ with
$gax\in T$. Computing both quotient measures on these domains reduces
preservation of measure to left invariance of the ambient measure.

Apply this to the norm-one group. The quotient integrands agree after
translation because the arbitrary coset representatives can be replaced by
$x$ and $gx$ using stabilizer invariance, and
$\operatorname{Ad}((gx)^{-1})Y=\operatorname{Ad}(x^{-1})X$. The measurable
equivalence transfers integrability and identifies the two integrals.
Applying `lieOrbital` on both sides expresses each integral as the
corresponding weighted term.
