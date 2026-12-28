# Coherent choices of induced elliptic representations

Mœglin–Waldspurger IV.1.2, p. 429 associates an elliptic representation
to a lifted parameter. Conjugation preserves its class, the circle scales
the twisted operators, and imaginary translation twists the representation.
Waldspurger §2.8, pp. 40–41 gives the point operator and its covariance
equation (1). Section 2.9, pp. 42–43 extends it to the twisted space
and gives the phase and twist laws. `EllipticOperatorExtensionStatement` formulates
the compatibility of these three operations for choices made on a section.

For two $\omega$-representations $\pi,\rho$, `OmegaRepresentation.IsTranslate`
with phase $a$ and imaginary parameter $t$ asks for one unitary map $U$
with
$$
\rho(g)U=e^{\langle t,H(g)\rangle}U\pi(g),\qquad
\widetilde\rho(\gamma)U
 =a e^{\langle t,H(\gamma)\rangle}U\widetilde\pi(\gamma).
$$
The two heights here are the group and twisted-space parts of `Height`.
The phase affects only the second equation.

Prescribe `EllipticRealization` models $M_i$ at representatives of the
zero split character parameters modulo conjugation and phase.
`EllipticSection.ExtendsModels` asks that a model at each lift of coordinates
$(i,a,t)$ satisfy the two equations relative to $M_i$. This specifies a
class up to unitary equivalence, without requiring identical Hilbert spaces.

Under the real reductive, torsor, height and character assumptions in the
statement, and assuming `Induction.DiscreteParabolicChangeStatement`,
such an extension exists. For **any two** extensions, the models at $p$
and $q$ satisfy the same equations with $(b,u)$ whenever $q$ is conjugate
to the translate by $u$ of the phase $b$ of $p$. This gives uniqueness
up to equivalence by taking $q=p$, $b=1$, $u=0$. The distribution characters
of the models, including all complex twists, then satisfy `ExtendsRows`.

The construction allows the phase freedom in the strong specialization
of the ordinary change of parabolic. It specifies no particular system of
normalizing factors for the standard intertwining integrals and makes no
assertion of independence of the prescribed models on the section.
