# Continuous descent for rational theta

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.5.5, printed pp. 1070–1071 (PDF pp. 510–511), define rational theta by
subtracting lower rational terms from the ordinary constant term. They use
continuity, extension to almost compact tests and factorization through the
invariant quotient. `RationalThetaStatement` treats this step for continuous
input maps on almost compact tests, with the conjugation and density properties
as hypotheses. The cancellation is the one in VIII.1.5 (1) and its proof,
printed pp. 945–946, with the rational maps in place of the compact maps.

## Test spaces and recursion

Fix the bottom Levi $\tilde M$ and suppress tildes in the formulas. The finite
partially ordered set indexes the Levis above $M$. For each $G$ use the
`Endoscopy.SimultaneousTransfer.Tests` record $A_G$ with test space $C_G$,
orbital forms, and quotient $Q_G$ by the common kernel of these forms. Give
$C_G$ a topology and $Q_G$ its quotient topology. The intended $C_G$ is
$C^\infty_{ac}(\tilde G(\mathbb R))$ with the cutoff topology and the forms
are the strongly regular orbital integrals. As in `RationalPhi`, one can use
the forms of all compact cutoffs if their common kernel gives the same
quotient. Fix Haar measures. The target $V$ stands for $I_{ac}(\tilde M,\omega)$
and is assumed Hausdorff with continuous addition and negation.

Use the following data.

* $\phi_G:C_G\to V$ is the ordinary $\phi_M^G$.
* $P_L^G:C_G\to Q_L$ is $\phi_L^{\mathrm{rat},G}$ for $L<G$, the quotient
  projection on the diagonal, and zero for $L\not\le G$. This is exactly the
  triangular array `CompactSystem.cφ`. Its abstract definition in `CompactTheta`
  allows the rational maps on almost compact tests. `RationalPhi` describes
  their construction from spectral data.

Assume continuity of the ordinary maps and all proper entries $P_L^G$.
Let $\Theta_G:Q_G\to V$ be the quotient row `CompactSystem.compactTheta`,
defined recursively using arbitrary linear representatives. On tests,
`rationalTheta` is the linear map
\[
 R_G(f)=\phi_G(f)-\sum_{L<G}\Theta_L(P_L^G(f)).
\]
It gives the formula of IX.5.5 directly on the larger domain. Its restriction
along the inclusion of compact tests gives the compact-source formula.

## Conjugation hypotheses

For $y$ indexing a conjugating element $g$ and a test $f$, let $\delta_G(y)$
stand for $\omega(g)^{-1} f\circ\operatorname{ad}g-f$. Let $q_{G,K}(y)$ be the
sum of the corresponding parabolic test terms with proper Levi $K$. In this
model $y$ may range over an arbitrary family, so the identities can be supplied
on compact tests alone. `RationalConjugation` is the pair of identities
\[
 \phi_G(\delta_G(y))=\sum_{K<G}\phi_K(q_{G,K}(y)),\qquad
 P_L^G(\delta_G(y))=\sum_{K<G}P_L^K(q_{G,K}(y))\quad(L<G).
\]
They express the ordinary and rational conjugation laws after removing the
ambient terms. The additional density hypothesis says that the orbital kernel
in $C_G$ lies in the closure of the complex span of the $\delta_G(y)$.
The statement leaves these inputs from harmonic analysis and the realization
of the test spaces on a particular real group as hypotheses.

## Conclusions

$R_G$ is continuous and vanishes on the indicated differences. It factors as
$R_G(f)=\Theta_G([f])$ with $\Theta_G$ continuous in the quotient topology.
Equivalently the full sum $\sum_L\Theta_L P_L^G$ recovers $\phi_G$. The quotient
row satisfying the recursion is unique among linear rows. The key distinction
from the algebraic density hypothesis of `CompactTheta` is the closure here.
Continuity of $R_G$ follows inductively before its descent, so its closed
kernel contains the closed span needed in the real case.
