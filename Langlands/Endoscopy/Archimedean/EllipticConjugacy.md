# Projective comparison for conjugate elliptic lifts

`EllipticConjugacyStatement` assumes `Induction.DiscreteParabolicChangeStatement`
and works with a group of inner type satisfying `IsConnectedRealPoints`. This
means the group realizes the real points of its hull and their identity
component is Zariski dense. Let $M,N$ be elliptic realizations of conjugate normalizer
lifts for the same twisted space and character. Then there is a phase $a$ and
a unitary isomorphism $Z$ intertwining the ordinary actions such that
$$\widetilde\pi_N(\gamma)Z=aZ\widetilde\pi_M(\gamma)$$
for every twisted point $\gamma$. This is `EllipticRealization.ProjectivelyEquivalent`.
For any such phase and any two character families with the same measure and
height, the second character is $a$ times the first on every test and at every
complex twist. No uniqueness of $a$ among arbitrary unitary isomorphisms is asserted.

The statement isolates a consequence of the induction and conjugacy conventions
of Mœglin–Waldspurger IV.1.2, p. 429, and Waldspurger, *La formule des traces
locale tordue*, §2.8, pp. 40–41. In corresponding chambers one may transport the
ordinary return map and obtain exact equivalence. Passing to the chosen target
chamber introduces a specializing self-intertwiner, scalar by the irreducible
imaginary line. This accounts for the possible phase and its independence of
the subsequent complex twist.
