# The recursive map on compact orbital classes

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.5, pp. 945–946, defines ${}^c\theta$ by removing the terms for proper
Levis from the ordinary weighted character map. `CompactThetaStatement`
is the linear algebra and orbital descent part of that construction.

Fix a bottom Levi $\tilde M$. Take the finite partially ordered set of twisted
Levis above it. `A G` is the system of tests and orbital forms for $\tilde G$,
with a fixed Haar frame, as in `OrbitalChart.compact`. The intended target
`V` is the almost compact orbital quotient `OrbitalChart.almost.Q` for
$\tilde M$. Allowing any complex module also allows composition with orbital
forms. For $L\le G$ the entry `C.cφ L G` is the compact map of VIII.1.3.
The diagonal is passage to the orbital class and the entries outside the order
relation are zero. The row `φ G` is the ordinary weighted character map
$\phi_{\tilde M}^{\tilde G}$ cited in VIII.1.5 from [81] §6.4.

`compactTheta` runs well-founded recursion on linear representatives. The
assertion concerns all test functions $f$ and their classes $[f]$. It says
that the row so obtained satisfies

$$
 \theta_G([f])=\phi_G(f)-\sum_{L<G}\theta_L({}^c\phi_L^G(f)).
$$

There is at most one such row. Equivalently, the whole sum over $L$, including
$G$, recovers $\phi_G(f)$. The constructed map kills the classes of normalized
conjugation differences.

The two inputs for existence and equivariance are explicit.

* `Density` is the implication from invariant distribution theory used on
  p. 946 in reducing factorization to equivariance. Each test with all orbital
  forms zero belongs to the sum of the images of
  $\delta_{G,y} f=\omega(y)^{-1}f\circ\operatorname{ad}y-f$.
* `Conjugation` combines the ordinary weighted character conjugation formula
  with VIII.1.4(2) for the compact maps. After subtraction of the ambient
  term $f_{\tilde G,y}=f$, sum the $f_{\tilde Q,y}$ for proper parabolics with
  fixed Levi $K$ to obtain `q G y K f`. The zero entries in `cφ` remove $K$
  that do not contain $L$.

The ordinary maps, their conjugation identity and the density input belong to
the local trace formula and twisted invariant distribution theory. This
statement takes the map identities as hypotheses. It does not establish
these inputs on a reductive group or assert the extension to almost compact
source tests.
