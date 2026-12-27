# The twist under induction in stages

`RefinementTwistStatement` compares the operators at a twisting point
in the direct and iterated compact pictures. This is a derived step for
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, V.1.2, p. 471, first display. The ordinary identification is the
isometry `ParabolicPair.refinementEquivalence`. The hypotheses on the
operators are the section formulas of `TwistedInductionStatement`.
The intertwining families that determine the weight require their own
comparison.

Let \(P\) be a parabolic pair for a real reductive group \(G\), and \(Q\)
a parabolic pair for the zero Levi of \(P\). Use a Hilbert representation
\(\sigma\) of the zero Levi subgroup of \(Q\), arbitrary complex exponents
\(\nu_Q,\nu_P\) and the normalized inductions
\[
 \tau=I_Q(\sigma,\nu_Q),\qquad \rho=I_P(\tau,\nu_P),\qquad
 \pi=I_{P'}(\sigma',\nu').
\]
Here \(P'=P.\mathrm{refinement}(Q)\), the coefficient is transported by
`refinementCoefficient` and the exponent `parabolicRefinementParameter`
combines the two exponents by addition in the split coordinates. Write
\(e:\pi\to\rho\) for the canonical isometry. Let the topological group
automorphism \(\theta\) of \(G\) restrict on the zero Levi subgroup to the
given automorphism \(\theta_0\). Take a multiplicative map \(\chi:G\to\mathbb C\).

For an inducing operator \(U\) and an induced operator \(T\), both bounded
complex linear, `TransformsSections` means that each continuous covariant
compact section \(f\) is carried to a vector represented by such a section
\(f'\) with
\[
 \widetilde f'(\theta g)=\chi(g)^{-1} U\widetilde f(g).
\]
The tilde denotes compact extension to the group in the given normalized
induction. Assume this formula for \((U,T)\) in the direct induction and
for \((U,V)\) in the inner induction \(\tau\), the latter with \(\theta_0\)
and the restricted character.

For any compact section as above in the direct picture, let \(v\) be its
vector. Then \(ev,eTv\) have continuous covariant representatives \(l,r\)
in the iterated picture with
\[
 \widetilde r(\theta g)=\chi(g)^{-1} V\widetilde l(g).
\]
Consequently any bounded operator \(D\) satisfying `TransformsSections`
with inducing operator \(V\) in the outer induction satisfies \(eT=De\)
on the entire Hilbert space. For every Borel structure with Haar measure
\(\mu\) on \(G\) and every compactly supported smooth test \(f\), the same
identification carries \(\pi_\mu(f)T\) to \(\rho_\mu(f)D\).
