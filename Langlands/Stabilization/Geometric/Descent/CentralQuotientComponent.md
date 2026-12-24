# The induced central quotient on each component

Arthur's geometric descent in *A stable trace formula II. Global descent
formulas*, §1, pp. 11–13, uses the original central data on a descendant.
To present such a torus as the kernel of an extension, the quotient groups
need simply connected covers compatible with the covers used in the
frames. This module derives the component construction for any multiple
group with a common induced central torus.

Let $C$ be a component with underlying group $G$, derived subgroup
$d:D\hookrightarrow G$ and simply connected cover $\pi:S\to D$.
For a supplied central quotient $q:G\to Q$, `CentralQuotient.exists_cover`
factors $q\circ d$ through its affine group image as an fppf projection
$p:D\to I$ and a closed inclusion $j:I\hookrightarrow Q$.
Commutators descend along $q$, so the image contains the derived subgroup
of $Q$. For the other inclusion, the composite $q\circ d$ factors through
every closed subgroup containing the commutators, by functoriality of the
derived subgroup. This factorization descends along the effective
epimorphism $p$. Thus $j$ exhibits the full derived subgroup of $Q$.

The kernel of $q\circ d$ is central in $D$ since $d$ is monic and $q$
has central kernel. It is closed in the finite center of the semisimple
$D$. Hence $p$ is a central isogeny. As $S$ is perfect, $p\circ\pi$ is
again a central isogeny. The derived subgroup $I$ is semisimple, so the
universal property of the simply connected cover applies to this composite.

`ComponentQuotient.ofMap` chooses the image data for a given projection.
`ofEmbedding` first forms an affine quotient by the closed normal subgroup
and applies reductivity of central quotients. `quotientAt` uses this on
each component. `ComponentQuotient.component` keeps the original $S$ and
`lift` and `project` give the projection identities on group schemes and
test points. This constructs the individual components before choosing
frames or a local product structure.
