# A projected Kostant point in each regular stable class

`Langlands.Endoscopy.Tempered.KostantCoverLiftStatement` is a geometric
step toward using the orbit identification (‡) of AGIKMS, Appendix D.5,
p. 190, with the splitting calculation of Lemma D.3.1. The choice of a
point on the Kostant section is motivated by Kottwitz, *Transfer factors
for Lie algebras*, §§5.5–5.9. The formulation with a central shift comes
from the Lie algebra decomposition for a simply connected derived cover.

Let $F$ be a field of characteristic zero and $K$ a separable closure,
both in `Type 0`. Let $G$ be a connected reductive group over $F$. Fix
a choice of simply connected derived cover $a$ and write $M$ for the
cover and $f$ for the differential of the composite $M\to G_{\rm der}\to G$.
Both $G$ and $M$ are affine and locally of finite type. Fix a Galois
pinning datum $d$ on $M$ over $K$ satisfying `IsRationalSplitting`.

For every $x\in\mathfrak g(F)$ with nonzero Lie discriminant and
scheme centralizer represented by a maximal torus, there exist

* $x'\in\mathfrak g(F)$ conjugate to $x$ by $G(K)$,
* a regular Cartan parameter $z$ for the split pinning of $d$, and
* $Y\in\mathfrak m(F)$ whose base change is a Kostant value for
  $z$ and that pinning,

such that the group scheme centralizer of $x'-f(Y)$ is all of $G$.
The conclusion allows the rational orbit to change within the stable
class. It supplies the lift needed in `KostantCoverIncidentStatement`
when $d$ is the rational pinning obtained by scaling the root vectors
by the principal coefficients.
