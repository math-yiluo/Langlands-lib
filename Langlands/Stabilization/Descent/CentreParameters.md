# Fixed centres and the two relative parameter spaces

`CentreParametersStatement` gives the reduction to the relative torus
at the start of the proof of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.3.3 (2), p. 61. This reduction
precedes the degree calculation used in vol. 2, VI.6.5, p. 709.

Use integral characters. Let $M$ be the character group of the Levi
centre, allowing torsion. The inclusion $i:X\hookrightarrow M$ describes
the characters of the quotient by the ambient centre. Thus the ambient
centre in these coordinates is the annihilator of $iX$. The omitted
simple roots give the model for the finite permuted basis of $X$.
A finite group $\Gamma$ acts compatibly on both modules, with a normal
subgroup $H$ representing the Galois image and an element $a$ representing
the twist. The induced twist $\theta$ on $Y=X_H$ is given explicitly
through its action on classes. No splitting of $i$ over the integers is
assumed.

The coinvariants $Y$ are finite free and $1-\theta$ has the same kernel
as its square. Put $T=\operatorname{Hom}(M,\mathbb C^\times)^H$ and
$P=\operatorname{Hom}(Y,\mathbb C^\times)$. Restriction gives a
surjection $r:T\to P$ taking $T^a$ onto $P^\theta$. Its kernel is
precisely the $H$-fixed ambient centre, by the formula for $r$ on classes.
On the fixed subgroups the kernel is the ambient centre fixed by both
$H$ and $a$.

Two points of $T$ give the same class in $P/(1-\theta)P$ if and only
if their ratio is $w\,(v/(v\circ a))$ with $v,w\in T$ and $w$ trivial
on $iX$. These formulas identify both parameter spaces after taking
the indicated quotients and use the same map $r$ on representatives.
They concern the character presentations of the centres. The construction
of these presentations for matrix groups is separate.
