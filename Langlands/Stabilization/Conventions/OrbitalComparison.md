# Orbital integrals for the full Levi

Arthur, *A stable trace formula I*, printed pp. 3, 15 and 17
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
writes $G_\gamma$ for the connected centralizer. His orbital integral
on p. 17, before the central averaging in (1.1), has factor
$|D(\gamma)|^{1/2}$ and domain
$(G_\gamma\cap G_V^H)\backslash G_V^H$. The comparison here takes one
nonarchimedean field $F$ of characteristic zero and the whole group
$G(F)$. Arthur's field element $D$ is the first nonzero coefficient
specified on p. 15.

Mœglin–Waldspurger, vol. I, I.2.4, printed pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
use a Haar measure on $G(F)$ and one on $H=G_\gamma(F)$.
For a semisimple point $\gamma=p\theta$ in a rational chart put
$Z=Z_G(\gamma;F)$ and $T=d(\operatorname{Int}(p)\circ\theta)$. Then
\[
 d=\left|\det(I-T\mid\mathfrak g/\ker(I-T))\right|_F^{1/2},
 \qquad
 I^{\tilde G}(\gamma,\omega,f)
 =d\int_{H\backslash G(F)}\omega(x)f(x^{-1}p\theta(x))\,d\nu_H(x)
\]
when $\omega$ kills $H$. The value is zero otherwise.
The term on p. 35 uses
$d(\theta^*)^{1/2}\Delta_1(\delta_1,\gamma)[Z:H]^{-1}
 I^{\tilde G}(\gamma,\omega,f)$.
The factor $d(\theta^*)^{1/2}$ belongs to transfer. It is distinct
from the orbital factor $d$.

`OrbitalComparisonStatement` compares the following constructions for
a connected reductive group with a twist of finite geometric outer order.

* `TraceFormula.Local.fullSemisimpleJ` with a compact open subgroup
  equals $d$ times `Endoscopy.SimultaneousTransfer.orbital` on the neutral
  quotient. Here $d$ is evaluated using `chartDiscriminant` and the
  residue-normalized absolute value. The test is Schwartz–Bruhat and the
  character is continuous. The centralizer is represented by the smooth
  affine group in `SemisimpleModel`.
* The integer $k=[Z:H]$ is the cardinality of the rational component
  quotient in `IdentityComponent.RationalComponentQuotient`. The identity
  component is taken before rational points. For `Components` the
  intermediate measure on $H\backslash Z$ is counting measure and
  the two outer quotient measures use the same ambient Haar measure.
  The projection $r$ from the neutral to the full quotient satisfies
  $r_*\nu_H=k\nu_Z$. In particular $k^{-1}J$ equals $d$ times the full
  quotient orbital integral. If $\omega$ is nontrivial on $Z$, then
  $J=0$, even if $\omega$ kills $H$. With trivial character the full
  integral before the factor $d$ is `TraceFormula.twistedOrbitalIntegral`.
* For regular transfer data and `Source.Converges`, the neutral value
  $J$ is `Source.normalized` and $k^{-1}J$ is `Source.fullIntegral`.
  Thus a coefficient multiplying the latter must be divided by $k$
  when paired with the former. Both already contain the source
  discriminant factor. This comparison concerns the orbital part of
  transfer and makes no identification of transfer factors.
* At the identity twist with trivial character the neutral value is
  $|D(p)|_F^{1/2}$ times `TraceFormula.orbitalIntegral` for $r_*\nu_H$.
  With the counting normalization on the intermediate quotient the same
  expression for $\nu_Z$ gives $k^{-1}J$.

These are identities of total Bochner integrals. The statement does
not prove absolute convergence. It does not assert that every choice of
two centralizer Haar measures satisfies `Components`.
