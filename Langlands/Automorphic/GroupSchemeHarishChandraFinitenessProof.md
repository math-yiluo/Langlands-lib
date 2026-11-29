# Harish-Chandra finiteness on the adelic parabolic quotient

`parabolicHarishChandraFiniteness` proves `ParabolicHarishChandraFinitenessStatement`
at universe `u`. It uses `parabolicLeviCenterRestriction` both to obtain the
arithmetic bound via `arithmeticHarishChandraFiniteness_of_leviCenterRestriction`
and as the center comparison in `parabolicHarishChandraFiniteness_of_arithmetic_and_center`.

For each fixed archimedean translate, the center comparison gives a finite
homomorphism from the ambient enveloping center to the Levi center. The
parabolic projection and right-translation covariance give the operator identity
for unnormalized Levi restrictions of left radical-invariant functions.
Extending the ambient cofinite ideal along this map gives a common cofinite
annihilator for the restricted functions at that translate.

The arithmetic bound uses strong induction on Lie dimension. The proper
standard parabolic constant terms are controlled by rational adelic finiteness
on the smaller Levis, and the fixed-profile cuspidal estimate bounds their
common kernel. Extension from a single finite double coset transfers the
resulting adelic bound to the arithmetic slice. In the final parabolic
reduction, the arithmetic bound yields rational finiteness on the supplied
Levi using a finite double coset cover at a compact open subgroup of the
given Levi level.

Iwasawa decomposition reduces the ambient functions to fixed right translates
restricted to the Levi. A Levi maximal compact conjugated by a radical point
into the ambient compact gives a pullback of the fixed profile space.
Finite coset representatives and finitely many evaluations on the ambient
profile space make the joint restriction map injective on the original span.
Each restriction space has the rational bound on the Levi, so the finite
product gives the required dimension bound.

The constant-term induction and cuspidal kernel follow Harish-Chandra,
*Automorphic Forms on Semisimple Lie Groups* (1968), Chapter I, §2,
Theorem 1 and §6, printed pp. 8 and 17–20. The arithmetic slice comparison
uses Borel–Jacquet, *Automorphic forms and automorphic representations*
(1979), §4.3 (1)–(2) and (i), printed p. 195. The restriction to the
Levi and the center comparison correspond to Mœglin–Waldspurger,
*Spectral Decomposition and Eisenstein Series* (1995), I.2.17, printed
pp. 37–38, with the unnormalized restriction used in Lean.
