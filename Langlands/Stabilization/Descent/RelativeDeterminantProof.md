# Comparing the Levi and ambient determinants

`relativeDeterminant` proves `RelativeDeterminantStatement`. It supplies
the determinant identity relating the coefficient normalization in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.2, p. 706, to the relative torus calculation of vol. 1,
I.3.3 (2), p. 61, used in VI.6.5, p. 709.

Rationalize the given sequence by flatness. Write $U,V,W$ for the
relative, Levi and ambient spaces, $i,p$ for the two maps, and $u,v,w$
for the respective endomorphisms $1-\theta$. Bars denote passage to the
quotient of each space by the kernel of its endomorphism.

The induced map $\bar i$ is injective since $i$ is injective and
$i u=v i$. Surjectivity of $p$ implies that of $\bar p$. The nonzero
Levi determinant makes $\bar v$ injective, so $\bar u$ is also
injective and hence surjective by finite dimensionality. To check
exactness in the middle, take $\bar b\in\ker\bar p$. Then
$p(vb)=w(pb)=0$, so $vb=i a$ for some $a$. Take $x$ with
$\bar u x=\bar a$. Now $\bar v(\bar i x)=\bar v\bar b$ and
injectivity gives $\bar i x=\bar b$. The reverse inclusion follows
from $pi=0$.

Apply the determinant formula for a stable subspace and its quotient to
$\ker\bar p$. Conjugacy by the isomorphism onto that kernel given by
$\bar i$, and the quotient isomorphism induced by $\bar p$, identify
the factors with $\det\bar u$ and $\det\bar w$. Take absolute values.

The split character lattices are finite as quotients of the central
character modules and free since torsion has been removed.
`Coefficient.quotientDeterminant` gives positivity for both global
data from their semisimplicity hypotheses. Semisimplicity also restricts
to the relative lattice by injectivity of $i$. Cancelling the ambient
factor yields the positive relative determinant and substituting it into
`Coefficient.iPrimeLevi` gives the coefficient formula.
