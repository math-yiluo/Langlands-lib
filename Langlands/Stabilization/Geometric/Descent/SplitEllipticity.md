# The split component of a neutral centralizer

Arthur, *A stable trace formula II. Global descent formulas*, §1, p. 12,
(1.4), uses ellipticity in the indicator $i$. The raw orbital expansion
in *A stable trace formula I. General expansions*, §2, (2.4), also uses
ellipticity. This module compares two formulations of that condition over
a field of characteristic zero.

Let $G$ be connected reductive, $x$ a rational point and $H$ the identity
component of its full centralizer, with inclusion $j$. An ambient split
component $i:A\to G$ commutes with $x$ on every test scheme. The
representing property of the centralizer and the connectedness of $A$
give `splitComponentLift`, a map $a:A\to H$ with $ja=i$. The factor
is closed and central because $j$ is a closed immersion.

Suppose each central cocharacter of $H$ maps to a central cocharacter
of $G$. For every central split torus $b:B\to H$, the image of $jb$
then lies in the center of $G$. Indeed all its cocharacters land there,
and `IsSplitTorus.range_le_of_cocharacters` gives the inclusion of
subgroup functors. Thus maximality of $i$ applies to any containment of
$a$ in $b$, proving `splitComponentLift_maximal`.

Conversely, if a split component of $H$ is also a split component of $G$
after composition with $j$, every central cocharacter of $H$ factors
through it by `IsSplitComponent.exists_comp_eq_of_isCentral`. This uses
affineness and finite type of $H$. Its image in $G$ is therefore central.
Together with existence of an ambient split component, these arguments
prove `elliptic_iff_isElliptic` for a semisimple point of a component.
Semisimplicity is included in `Component.Elliptic`.
