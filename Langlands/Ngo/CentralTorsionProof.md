# A common root of unity for all characters

`Langlands.Ngo.centralTorsion` proves [CentralTorsionStatement](CentralTorsion.md).
Let $i:U^\times\to K^\times$ be the map on units induced by a field extension.
For a point $p$ of a split torus over $K$, write $a(x)=(Lx)(p)$ in the
character chart $L$. The criterion converts finite order values from $U$
with $a(\alpha)=1$ for every root into a single presentation
$p=(Cy)(i(\zeta))$ in the dual chart $C$, with
$\zeta^{\langle\alpha,y\rangle}=1$ in $U^\times$ for every root.

## Choosing compatible exponents

The homomorphism `values` sends addition in the character lattice $X$ to
multiplication in $K^\times$. Its image $A$ is finitely generated since
$X$ is. Each element of $A$ is the image of a finite order unit of $U$,
so $A$ is torsion. Thus `CommGroup.finite_of_fg_isMulTorsion` makes $A$
finite. As a finite subgroup of the multiplicative group of a field, $A$
is cyclic. Its generator $g$ is itself a character value, so the hypothesis
supplies a finite order unit $\zeta$ of $U$ with $i(\zeta)=g$.

To make the exponents additive, `common_unit` regards $A$ as an additive
$\mathbb Z$-module. The map $d:\mathbb Z\to A$ given by $d(n)=g^n$ is
surjective. Since $X$ is free, `Module.projective_lifting_property` lifts
$a:X\to A$ through $d$ to a linear form $f:X\to\mathbb Z$. Hence
$a(x)=i(\zeta)^{f(x)}$ for all $x$.

## Recovering the point and the root equations

The perfect pairing of the root datum gives $y$ with
$f(x)=\langle x,y\rangle$. By `on_cochar` and compatibility of the charts,
$Lx$ has value $i(\zeta)^{\langle x,y\rangle}$ at $(Cy)(i(\zeta))$.
Since $L$ is surjective, the two points agree on all characters.
`CentralTorsion.ext` transports their evaluations to affine points and
applies `SplitCharacterPoint.ext_of_isSplitTorus` to conclude equality.
For each root $\alpha$, injectivity of the field map reflects the equality
$i(\zeta^{\langle\alpha,y\rangle})=a(\alpha)=1$ back to $U$.

Conversely, the same evaluation formula gives the required finite order
unit $\zeta^{\langle x,y\rangle}$ for each $x$. Applying $i$ to the
prescribed root equations gives trivial root values.

This calculation supplies the pointwise criterion for the presentation in
[`HasCentralRepresentatives`](EndoscopicKottwitz.md). It is motivated by
the map on central components in Ngô, *Le lemme fondamental pour les algèbres
de Lie* (2010), Proposition 3.9.7, p. 53, and the character restriction in
the proof of Proposition 8.2.7, pp. 147–149. Existence of representatives in
the integral components is a separate geometric assertion.
