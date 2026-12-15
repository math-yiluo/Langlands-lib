# Section coordinates for the twisted action modulo the centre

The source is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.5.1, printed pp. 1203–1204
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The section description below derives from their formula for the automorphic
term using the [rational chart](RationalPullback.md). It separates the issue
of square integrability modulo the split centre from the spectral decomposition.
All names below belong to `Langlands.Endoscopy.RationalPullback.Central`.

## The central quotient

`Datum Γ A` uses a topological group $G$, subgroups $\Gamma$ and
$A\le Z(G)$ and a bicontinuous automorphism $\theta$ preserving both
subgroups in both directions. The circle characters $\omega$ of $G$ and
$\chi$ of $A$ satisfy

$$\omega|_\Gamma=1,\qquad \chi|_{\Gamma\cap A}=1,\qquad
\chi(\theta z)=\chi(z)\omega(z)\quad(z\in A).$$

This allows the character $\chi_G$ of X.5.1 when supplied with these
properties. MW additionally normalizes it to be trivial on $A_G^\theta$.
This definition deals with any compatible unitary character and does not
construct the adelic splitting or single out a normalized character.

Set $Y=\Gamma\backslash G$, implemented by `LeftQuotient Γ`. Given
$\pi:Y\to Q$, `Section A π` supplies $s:Q\to Y$ and $c:Y\to A$ with

$$ \pi s=1_Q,\qquad \pi(yz)=\pi(y),\qquad s(\pi y)c(y)=y. $$

Thus $\pi$ is surjective and two points lie in the same fibre exactly when
they belong to the same $A$-orbit. Centrality identifies this base with
$\Gamma A\backslash G$. The stabilizer in $A$ of $\Gamma g$ is
$A\cap\Gamma$, since $gzg^{-1}=z$. Consequently `phase`,
$p_s(y)=\chi(c(y))$, ignores ambiguities in $c$. For a second section $s'$,
`transition` is $q\mapsto p_s(s'(q))$.

For an actual left invariant function $\phi$ let $\bar\phi$ be its descent
to $Y$. `restrict` evaluates $\bar\phi$ at $s(q)$, and `extend` sends a
function $f$ on $Q$ to $y\mapsto p_s(y)f(\pi y)$. For a measure $\nu$ on
$Q$, `Represents` requires the pointwise $\chi$ transformation law and
$\bar\phi\circ s=v$ almost everywhere for $v\in L^2(Q,\nu)$, implemented by
`Lp ℂ 2 ν`. There is no measure or integrability test on $Y$. In particular
restriction here always starts with an actual function.

## Weighted compositions

Write $r_x(q)=s(q)x$ (`translated`) and $t_a(q)=\bar\theta^{-1}(s(q)a)$
(`twisted`) in $Y$. In the rational argument $\theta^{-1}(d^{-1}ga)$
the factor $\theta^{-1}(d^{-1})$ lies in $\Gamma$, so it disappears both
in $Y$ and from the weight. Substituting `extend` into the MW formula gives
`multiplier` $m_a(q)=\bar\omega(t_a(q))p_s(t_a(q))$. Here $\bar\omega$ is
`quotientUnitaryWeight` on $Y$. It need not descend to $Q$ on its own.

`Realizes` specifies families of surjective complex linear isometries
(`UnitaryOp`) by the following equalities almost everywhere for each vector
and each choice of parameters, including $d\in\Gamma$.

$$ R(x)v(q)=p_s(r_x(q))v(\pi r_x(q)),\qquad
T_d(a)v(q)=m_a(q)v(\pi t_a(q)). $$

`Invariant` requires measure preservation, including measurability, of all
$\pi r_x$ and of $\pi\bar\theta^{-1}s$, and measurability of
$\pi\bar\theta s$. `MeasurableSection` requires measurability of $s$ and of
$p_s$ as a complex function. These predicates keep the base measure separate
from measurability of $\pi$ and continuity of $\omega$. The definitions
alone assert no existence of sections, measures or operators.
