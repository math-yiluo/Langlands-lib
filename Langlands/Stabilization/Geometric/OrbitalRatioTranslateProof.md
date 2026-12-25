# Proof of the change of orbital measure under translation

`Langlands.Stabilization.Geometric.orbitalRatioTranslate` proves
`OrbitalRatioTranslateStatement` in three steps.

1. The private lemma `OrbitalLift.transport` handles an equality of
   subgroups $Q=P$ of a group carrying a topology. Substituting $P$ for
   $Q$ gives the original measure, with its nonvanishing, regularity and
   right invariance intact. If two functions on the respective quotients
   differ by a constant unit $b$ on representatives, induction on
   quotients gives this relation everywhere. Multiplication by $b$
   preserves integrability in both directions and scales the integral
   by $b$.
2. Let $k$ be the image of $t$ in the height domain. For every $g$ in the
   height domain, `GlobalCentralTorus.conj_embedAt` gives $gk=kg$.
   `OrbitalLift.centralizer_mul` therefore identifies the centralizers of
   $x$ and $kx$, and $g^{-1}(kx)g=k(g^{-1}xg)$. Evaluating the test at
   these points supplies the constant $\zeta_S(t)^{-1}$ by
   `GeometricTests.equivariant`. The private lemma `OrbitalLift.compare`
   combines this with the first step: the transported measure $m'$ has
   `HEq m'.ν m.ν`, the orbit functions are integrable for $m'$ exactly
   when they are for $m$, and
   $O_{kx,m'}(f)=\zeta_S(t)^{-1}O_{x,m}(f)$ for every test $f$.
3. The private lemma `OrbitalLift.orbit_translate` shows that the two
   representatives have the same orbit under conjugation and the central
   torus: in the orbit formula replace $z$ by $zt$ in one direction and
   by $zt^{-1}$ in the other. This handles the class condition of
   `DistributionBasis.OrbitalRatio`. The second step supplies the
   integrability equivalence. Multiplying the value equation by the
   character factor gives the implication from the ratio $a$ for $x$ to
   the ratio $\zeta_S(t)^{-1}a$ for $kx$; cancelling the nonzero factor
   $\zeta_S(t)^{-1}$ gives the converse.
