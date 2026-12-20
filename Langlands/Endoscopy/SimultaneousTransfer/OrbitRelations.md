# Formal orbital rows with character

A local descent formula can use different representatives for the same rational
orbit. `Source.orbitClass` gives a common space in which to compare the resulting
finite rows. The construction uses the change of representative in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.1 p. 28 and I.2.4 pp. 34–35, with a view to I.4.12 (9) pp. 99–100.

Take the free complex vector space on strongly regular rational points. For
$q=g^{-1}p\alpha(g)$, divide out by the span of
$[q]-\omega(g)^{-1}[p]$. Thus the character on the orbital integral, as opposed
to that on the transfer factor, governs the relation. A stabilizer element with
nontrivial character makes the corresponding generator zero by scalar
cancellation. `orbitClass_collect` expands a finite row into singletons, applies
the relation to each, and adds the resulting coefficients at the chosen
representatives. The conjugation identities are needed only on the support.

Any family of vectors satisfying this transformation law annihilates the span
by linearity. For a coherent source with convergent integrals over a
nonarchimedean local field of characteristic zero, apply this to normalized
orbital forms. The [conjugation formula](OrbitWeights.md) on test classes
uses invariance of the discriminant and the orbital character law. Evaluating
on a test class proves the required identity of linear forms. Hence equality
of formal classes implies equality on every test. No separation of orbital
integrals is required.
