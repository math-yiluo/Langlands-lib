# Proof that the normalized orbital integrals give coordinates

`orbitalBasis` proves `OrbitalBasisStatement` in its full universe
generality, `OrbitalBasisStatement.{u,v,s,w}`. The statement is the linear
algebra behind the reduction to orbital integrals in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, Progress in
Mathematics 316, Birkhäuser, 2016, §II.3.2, printed pp. 279–282. The
existence proof on p. 281 begins: by linearity it suffices to treat the
orbital integral of an element whose semisimple part lies in the class
$\mathcal O$. The ρ-terms are then defined on these orbital integrals by
formula (5) on p. 282. The theorem shows that the normalized orbital
integrals at representatives of the relevant orbits form a basis of the
local geometric space. Hence a linear map on that space is determined
freely by its values on them.

## Normalization

The measures and scales are those carried by `OrbitMeasure`, and none is
changed. For a representative $x_i$ with data $L_i$ (a group $M_i$ with a
continuous isomorphism $e_i : M_i \to G$, a subgroup $Z_i$ fixing $x_i$, an
open-positive measure $\nu_i$ on $Z_i\backslash M_i$ and a nonzero scale
$s_i$), the basis vector $B_i$ satisfies, for every test $f$,
$$
  B_i(P.\mathrm{test}(f)) = s_i \int_{Z_i\backslash M_i}
    f\bigl(e_i(\bar g)^{-1} x_i\bigr)\,\omega\bigl(e_i(\bar g)\bigr)\,d\nu_i(q),
$$
where $\bar g$ is the representative `q.out` of the coset $q$. This is
`OrbitMeasure.Represents`, that is `OrbitMeasure.value` with the integrand
`OrbitMeasure.integrand`. Any discriminant factor in a chosen normalization
of the orbital integral sits in $s_i$.

## The implemented argument

**The functionals.** For each $i$, `OrbitMeasure.existsUnique_represents`
gives a unique functional $\tau_i$ on the test quotient that represents
$L_i$. It uses the hypothesis `(L i).Descends`: the integrals converge and
vanish on the kernel of `P.test`. Triviality of $\omega$ on the stabilizer of
$x_i$ is the hypothesis of `OrbitMeasure.support_represents`. That result
shows that the support of $\tau_i\circ P.\mathrm{test}$ lies in the closure
$C_i$ of the orbit of $x_i$ and contains $x_i$.

**Membership in the local geometric space.** The orbit of $x_i$ lies in the
closed fibre $\pi^{-1}(c)$, so $C_i$ does too. `OrbitalSpace.fiberSupport`
with the finite set $\{c\}$ then places $\tau_i$ in
`geometricAt A (classFilter p c)`. This step uses the hypotheses that $Y$
is Hausdorff, locally compact and totally disconnected.

**Spanning.** Support is stable under the action (the private lemma
`translated_support`). If $z$ lies in the support and $f$ vanishes on its
$g$-translate, pull $f$ back along $g^{-1}$. By `OrbitalSpace.transforms`
the image of that pullback in the test quotient is
$\omega(g^{-1})\,P.\mathrm{test}(f)$, and $\omega(g^{-1})$ is a unit. So
the whole orbit of $x_i$ lies in the support. Let $y$ be a point of the
fibre over $c$ that passes the positivity test
`Distribution.PositiveStabilizer`. The coverage hypothesis puts $y$ in the
orbit of some $x_i$. Then $\tau_i$ is supported on the closure of the orbit
of $y$, which equals $C_i$, and sees $y$. This is
`OrbitalSpace.CoversFiber c (Set.range τ)`, and
`OrbitalSpace.geometricAt_le_span` gives spanning.

**Independence** (the private lemma `independent`). Take a finite relation
$\sum_j b_j\tau_j = 0$ with some $b_k\neq 0$. Among the indices with nonzero
coefficient, choose $i$ with $C_i$ maximal for inclusion
(`Finset.exists_maximalFor`). Suppose $x_i\in C_j$ for some $j\neq i$ with
$b_j\neq 0$. Invariance of $C_j$ gives $C_i\subseteq C_j$, and maximality
gives $C_i=C_j$. Orbits with equal closures are equal (the private lemma
`orbit_eq_of_closure`): by `OrbitalSpace.orbit_isLocallyClosed` the orbit
of $x_i$ is the intersection of an open set with $C_i$, and that open set
meets the other orbit, which is dense in $C_i=C_j$. Equal orbits contradict
the injectivity of $i\mapsto$ orbit of $x_i$, since $j\neq i$. Hence
$x_i$ lies outside the closed set $Z=\bigcup_{j\neq i,\ b_j\ne 0} C_j$.
Since $x_i$ is in the support of $\tau_i\circ P.\mathrm{test}$, some test
$f$ vanishing on $Z$ has $\tau_i(P.\mathrm{test}(f))\neq 0$. Every other
term vanishes at $P.\mathrm{test}(f)$, so evaluating the relation there
gives $b_i\,\tau_i(P.\mathrm{test}(f))=0$, a contradiction.

**The basis and its uniqueness.** `Module.Basis.mk` turns the independent
spanning family $(\tau_i)$, viewed in the subspace, into a basis $B$ with
$B_i=\tau_i$, so $B_i$ represents $L_i$. A basis $B'$ with the same
property agrees with $B$ index by index, by the uniqueness part of
`OrbitMeasure.existsUnique_represents`. Bases are compared through their
underlying functions (`DFunLike.ext`).
