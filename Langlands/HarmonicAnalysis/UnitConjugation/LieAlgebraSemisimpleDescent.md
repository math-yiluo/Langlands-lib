# Semisimple descent of regular orbital density

Let \(F\) be a nonarchimedean local field of characteristic zero and
\(A\) a finite-dimensional semisimple \(F\)-algebra with its module
topology. Equip its unit group with the Borel σ-algebra. Assume regular
orbital density for every semisimple \(F\)-algebra of dimension strictly
less than \(\dim_F A\). `lieAlgebraSemisimpleDescent` gives each point
outside the sum of the center and the nilpotent cone a clopen invariant
neighbourhood \(V\) with the following property. Every invariant
distribution annihilates all tests supported in \(V\) whose regular
orbital integrals vanish. The field and algebra universes are independent.

The clopen slice theorem realizes \(V\) as the saturation of a slice
in a smaller semisimple centralizer algebra \(B\). Injectivity of the
adjoint on the complementary summand gives the regularity comparison.
The unit groups have two-sided Haar measures by unimodularity. The
principal test pushforward lifts the restriction of an ambient test
to a product test on \(A^\times\) times the slice. The restricted
invariant distribution evaluates the pushforward by first integrating
in the \(A^\times\) variable, then applying an invariant distribution
on the slice. Extend the slice test and distribution by zero to \(B\).
The orbital integral comparison gives regular orbital vanishing in
\(B\), where the induction hypothesis makes the evaluation zero.

For a test vanishing on the central translates of the nilpotent cone,
every support point lies in such a neighbourhood. Clopen gluing then
gives `lieAlgebraDensityOffCentralNilpotent`. This is the reduction in
Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups* (AMS, 1999), Lemma 3.9 and Corollary 3.10. The proof uses
principal fiber integration on the clopen slices for \(A^\times\).
