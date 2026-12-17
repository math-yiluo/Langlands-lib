# Counting surviving twists

`Langlands.Endoscopy.Weighted.SurvivingTwistsStatement` concerns the
numerator of Waldspurger's multiplicity in *À propos du lemme
fondamental pondéré tordu*, §5.4 pp. 152–153 before (2)
(`waldspurger-2009-twisted-weighted-fl`). The comparison uses the
integral support and Frobenius calculations in *L'endoscopie tordue
n'est pas si tordue, intégrales orbitales*, manuscript §5.7 pp. 65–68
(`waldspurger-endoscopie-tordue-2006-manuscript`).

Let $\Gamma$ act by automorphisms on a group $G$ of geometric points.
Let $j:R\hookrightarrow G$ identify the rational points with
$G^\Gamma$. Let $B$ be a [twisted space](../TwistedSpace.md) under $G$,
let $\eta$ be a point, and take subgroups $I\le M\le G$ with $I$
centralizing $\eta$. Put

$$
 Y_\eta=\{y\in M : \gamma(y)^{-1}y\in I
                     \text{ for every }\gamma\in\Gamma\}.
$$

`TwistRepresentatives Γ M I t` means that the $t_i$ belong to this
locus, cover it up to left multiplication by $M^\Gamma$ and right
multiplication by $I$, and are separated modulo these multiplications.
In §5.4, $I=Z_M^\theta M_\eta$ and a second subgroup $N$ is $M_\eta$.
For a geometric subgroup $A$ write
$A_y(F)=j^{-1}(y A y^{-1})$, represented by `rationalTwistSubgroup j A y`.

Fix an integral subgroup $K\le M$ and a set $U$ of integral twisted
points. They are intended over the maximal unramified extension.
`twistSurvives Γ B M η U y` means that $g y\eta y^{-1}g^{-1}\in U$
for some $g\in M^\Gamma$. Thus only the rational part of $U$ is tested
on the rational conjugates in the application. Since `B.conj x` acts
by $x^{-1}(\cdot)x$, the Lean expression uses $(gy)^{-1}$.

For every $a\in Y_\eta$ with $\xi=a\eta a^{-1}\in U$ assume an
`IntegralTwistModel` at $\xi$. Write $I'=a I a^{-1}$ and $N'=a N a^{-1}$.
The model has the following properties.

* $I'$ is $\Gamma$-stable and $q:I'\to C$ has kernel $N'$, where $C$
  is finite abelian. A Frobenius element $F\in\Gamma$ acts by an
  automorphism $\phi$ of $K$ and intertwines $q$ with an automorphism
  $\sigma$ of $C$. The restriction of $q$ to $I'\cap K$ satisfies
  [the integral component hypotheses](IntegralTwistClasses.md).
* A $\phi$-fixed element of $K$ is $\Gamma$-fixed. For $k\in K$,
  membership of $F(k)^{-1}k$ in $I'$ implies membership of every
  $\gamma(k)^{-1}k$ in $I'$.
* Conjugation by $K$ takes $\xi$ into $U$. Conversely, if $m\in M$
  satisfies $m\xi m^{-1}\in U$, then $m\in K N'$.

The statement asserts that the set $S$ of surviving indices is finite
and for each $i\in S$,

$$
  [I_{t_i}(F):N_{t_i}(F)]=|S|.
$$

It allows $S=\varnothing$. No integral base point is required in that
case. For a surviving $i$ the base point can be changed by
$a=g t_i$ with $a\eta a^{-1}\in U$. Right translation by $a^{-1}$
then expresses the parameters relative to $\xi$. The support condition
reduces the surviving double classes to integral representatives.
Even a change by a nonintegral element of $I'$ changes the component
of the Frobenius defect only by a coboundary. This is why the component
map is specified on all of $I'$. The rational index is governed by
$C^\sigma$, since fixed components can be lifted already in $K$.
The model assumptions, in particular the geometric support assertion
of §5.7 (1), still require verification for the hyperspecial groups.
