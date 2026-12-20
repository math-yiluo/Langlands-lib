# Stable orbital forms with an auxiliary central character

Use the [auxiliary central extension](Auxiliary.md) $C\to J\to H$ and
compatible rational charts, with $J=G'_1$ and $H=G'$. Fix a continuous
character $\chi=\lambda_1$ on $C(F)$. These formulas follow
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.1, pp. 27–28, and I.2.4, pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The character is an input. Identifying it via the auxiliary dual embedding
is separate from the test-space construction.

`Auxiliary.testSpace` consists of locally constant complex functions on
the upstairs chart with

$$
 f(i(c)p)=\chi(c)^{-1}f(p),\qquad
 f(p)\ne 0\ \Longrightarrow\ \pi(p)\in K
$$

for some compact $K\subset H(F)$. This is compact support modulo $C(F)$
in the projected coordinates. Indeed the projection on points is
continuous, open and surjective with kernel $i(C(F))$ in this setting,
and the support of a locally constant equivariant function is closed and
saturated. For addition take the union of two compact sets. Scalar
multiplication preserves each support bound.

`Stable` takes a lifted conjugation action, projected centralizer models,
a Haar measure on $H(F)$, a compatible neutral orbital measure for each
regular lift, and finite transversals of the stable classes. For such a
lift $p$, write $\delta=\pi(p)$ and $H_\delta$ for the neutral centralizer.
`Auxiliary.orbit` sends $H_\delta(F)x$ to $p^x$. This is well-defined by
the fixing property of the projected model and the right action law.
`Auxiliary.restriction` pulls tests back to this quotient. `Stable.normalized`
uses the downstairs differential and the quotient measure to form

$$
 I(p,f)=D^{\widetilde H}(\delta)^{1/2}
 \int_{H_\delta(F)\backslash H(F)}f(p^x)\,d\dot x.
$$

`Stable.tests` uses $S(p,f)=\sum_{r\in R_p} I(r,f)$, one term per rational
class in the geometric class of $p$. The associated `Tests.Q` is the
quotient by the common kernel of all these stable forms. The definition
uses the supplied transversals and absolute convergence.

* `StableConvergenceStatement` reduces convergence to
  [`SemisimpleOrbitProperStatement`](Source.md) and
  [`OrbitIntegrableStatement`](OrbitRestriction.md). The map recording
  the projected orbit is proper. Under that map, nonzero restrictions
  land in $K$. The integrand pulled back to $H(F)$ is continuous even
  when the original test does not have compact support upstairs.
* `Stable.Coherent` asks for transport of the chosen neutral Haar
  measures by conjugation when the lifts are related by rational
  conjugation and central translation. `StableCovarianceStatement`
  assumes this and convergence. If $q$ is geometrically conjugate to
  $i(c)p$, the sum for any transversal at $q$ equals $\chi(c)^{-1}$
  times the sum for any transversal at $p$. Translation by $i(c)$ pairs
  rational classes, and the coefficient comes from the test. Taking
  $c=1$ includes independence of the transversal.

Both statements are formulated for characteristic zero nonarchimedean
local fields. This file does not prove them or compare different
auxiliary extensions.
