# The standard weighted fundamental lemma for Lie algebras

`StandardLocalIdentity` states the equal-characteristic local identity
of Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Theorem 16.6, equation (16.1.1), p. 152. It uses
the local weights of Definition 16.1 and pp. 149–150, the restriction
to elliptic unramified Levi data on p. 151, and stable subtraction as
in Definition 16.5 on p. 152.

## Local data and range

Let $F$ be a nonarchimedean local field of prime characteristic $p$.
The map `π` is a surjective continuous unramified quotient of the
absolute Galois group onto a finite group $\Gamma$. We require
$p\nmid |W_G|$ for the geometric Weyl group and $p\nmid|\Gamma|$.
There is no additional lower bound on the residue cardinality.

In `E : RootInduction ρ σ S M`, $\sigma$ is the original action on
the common torus and $\rho$ its Levi Weyl twist fixing the dual point
$\kappa$. The ordinary Levi has roots $M$ and the endoscopic Levi has
roots $S$. `E.HasChamber` requires a $\rho$-fixed integral cocharacter
regular on $S$. It specifies a way to choose a stable positive system
for the endoscopic Levi. This condition makes sense also for an empty
set of elliptic lifts. `InvariantFrame σ e` expresses invariance of the
Euclidean metric under the full Weyl group and the original action.
All induced frames come from this same metric by the integral character
coordinates of `A : InducedDiagram E`.

`L : E.LocalData A π e` supplies the ordinary embedded Levi and its
[local Lie family](LocalLieFamily.md), and one such pair for each
reachable induced root system. The normalization hypotheses require
quasi-split groups, integral pinnings, unit scalings and mass one for
the largest compact subgroup of each stabilizer. The underlying
families already use hyperspecial mass one in each ambient group.
They evaluate the unit of the model Lie lattice with the discriminant
factor and the projected volume of the convex hull of negative
Iwasawa heights. The ordinary rational class weight must satisfy
`E.IsCharacter` in [every centralizer chart](InducedCharacter.md).
`LocalData.ofFamilies` constructs these data from the families and
the separate character existence assertion for the quasi-split Levi.

## Equation

The variable $b'$ ranges over `IntegralRegularParameter π ρ S`.
Its toral representatives have integral values on the whole character
lattice, and every ambient root has nonzero value over the separable
closure. The reduction may be singular. `E.image` takes the $M$-orbit
of the same representative. At each induced node `restrict.map`
uses the common coordinates to restrict $b'$.

Write $Z_\tau(R)$ for the $\tau$-fixed complex dual torus points
annihilating all coroots in $R$. For each elliptic lift $q$ of $\kappa$
modulo $Z_\sigma(G)$ let $R_q$ be its induced root set. Then
`L.Equation` is

$$
J_M^{G,\kappa}(b) =
[Z_\rho(S):Z_\sigma(M)]\,
\sum_q [Z_\rho(R_q):Z_\sigma(G)]^{-1}\,
S_{M'}^{G'_q}(b'), \qquad b = \operatorname{image}(b').
$$

Here $G$ in a root argument denotes the full root set.
`E.lifts.inducedElliptic` takes the finite-index terms of the coset
$\kappa Z_\sigma(M)/Z_\sigma(G)$. `E.entry` maps each lift to its
starting node, retaining multiplicities in the sum. `E.tower.stable`
computes the stable term from the induced families with character one
by subtracting all proper trivial-datum terms with their inverse
indices. This recursion uses the full proper parameter sets on the
[reachable subsystems](InducedDiagram.md).

`L.realization` supplies the same data to `StandardDiagram.Realization`.
`equation_iff` is definitional. Assuming `ToralIntegralStatement`,
`supported` proves the support condition for every family and
`all_iff_integral` applies the vanishing off the integral locus to
extend the equation to all regular parameters. The local identity
itself is stated here without proof.
