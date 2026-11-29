# Transfer of regular orbital vanishing to a Lie algebra slice

Let \(B\) be a subalgebra of a finite-dimensional algebra \(A\) over a
field, with a Hausdorff ring topology on \(A\). Both unit groups are
locally compact and second countable with their Borel structures. Take
left Haar measure \(\mu_A\) on \(A^\times\) that is also right invariant
and inversion invariant.

Let \(U\) be a \(B^\times\)-invariant clopen subset of \(B\) with
clopen saturation \(\Omega\) in \(A\). Suppose every ambient unit
transporting one point of \(U\) to another belongs to \(B\) and every
point of \(U\) regular in \(B\) is regular in \(A\). Take a surjective
linear map \(P\) between the Schwartz–Bruhat spaces of \(A^\times\times U\)
and \(\Omega\), satisfying
\[
 (Pa)(gyg^{-1})=\int_{B^\times}a(gh,h^{-1}yh)\,d\mu_B(h)
\]
for a fixed left Haar measure \(\mu_B\) on \(B^\times\).

If \(Pa\) extended by zero from \(\Omega\) has vanishing regular
orbital integrals on \(A\), then the test
\[
y\longmapsto \int_{A^\times} a(g,y)\,d\mu_A(g),
\]
extended by zero from \(U\), has vanishing regular orbital integrals
on \(B\). The theorem applies to every choice of compatible quotient
measure in the slice vanishing condition.

For a regular point \(x\) of \(B\) in \(U\), the transporter condition
identifies the two stabilizers. Push the slice stabilizer's measure
forward and construct a compatible ambient quotient measure. The
principal fiber integral identity then compares the integral of the
pushforward on the ambient orbit to the integral of the Haar average
on the slice orbit. Haar uniqueness accounts for the scalar between
the measure used in the slice quotient and the measure used in the
test pushforward. To verify ambient absolute convergence for every
test, restrict the test to \(\Omega\) and lift it through the
surjective principal pushforward. The orbit stays in \(\Omega\).
Ambient regularity now gives zero. A slice point outside \(U\) has
orbit disjoint from \(U\), so its integrand is zero.

This proves the orbital integral comparison used in the descent
argument of Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups* (AMS, 1999), Lemma 3.9, using the stabilization
and measure normalization hypotheses in
`LieSliceOrbitalVanishingStatement`.
