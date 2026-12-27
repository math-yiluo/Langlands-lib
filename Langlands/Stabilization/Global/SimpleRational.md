# Rational conjugacy and restrictions on the auxiliary regular locus

`Langlands.Stabilization.Global.SimpleRationalStatement` is a sufficient
criterion for [the geometric hypotheses on a simple coordinate](SimpleLevi.md).
It concerns the stabilizer comparison in Arthur, *The Endoscopic Classification
of Representations*, §2.1, Corollary 2.1.2, pp. 61–62, in particular (2.1.11).
The case of trivial outer action is relevant to Mok, *Endoscopic Classification
of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §3.1,
Proposition 3.1.1(b), (3.1.9), p. 44. The criterion is derived here to pass
from group calculations to the auxiliary spaces of simultaneous transfer.

Let $F$ be a nonarchimedean local field. For a stable space with base group
$H$, a homomorphism $\rho:H(F)\to G$ and a system of symmetries $B$, say
that $B$ represents $d\in G$ if a member acts on base points through
conjugation by $d$ after applying $\rho$, with multiplier one on paired
regular lifts. Coverage means each $g\in G$ belongs to $\rho(H(F))d$
for some represented $d$. The first assertion gives coverage if $1$ is
represented and either $\rho$ is surjective or a second represented element
$\varepsilon$ has $g\varepsilon^{-1}\in\rho(H(F))$ for every $g$
outside the image.

For the second assertion fix a local family $Z$, an elliptic coordinate $e$
and $\rho$ for the top stable space. Assume `Z.RationalGeometry e ρ`.

* The homomorphism is injective, the base twist acts trivially on rational
  points, the auxiliary central character at the top is trivial and the top
  symmetries give coverage.
* There are no irrelevant restrictions. The auxiliary projections at the top
  and at the lower occurrences preserve and reflect strong regularity.
* In two occurrences of a common pair, both base Levi charts send each base
  point into the same conjugacy class in $G$ after applying $\rho$.
* Every lower symmetry has multiplier one on paired regular lifts. The base
  Levi chart sends a point and its image under that symmetry into the same
  conjugacy class in $G$ after applying $\rho$.

Then `Z.SimpleGeometry e` holds. In particular the repeated occurrences and
lower symmetries satisfy the required relations on common regular points
upstairs. The two conjugacy conditions are on all rational base points.
For even special orthogonal groups one may take $G$ to be the full isometry
group if both components are represented. The hypotheses on multipliers,
regularity and occurrences must be verified for the chosen local family.
