# Fourier local integrability for distributions invariant under a large subgroup of units

`lieAlgebraSubgroupFourierRegularity` proves
`LieAlgebraSubgroupFourierRegularityStatement` with independent field and
algebra universes. Let \(\Gamma\) be an open finite-index subgroup of \(A^\times\)
containing the commutator subgroup. If a \(\Gamma\)-invariant distribution
\(T\) is supported in the closure of the full unit-group saturation of a
compact set, its Fourier transform is represented by a locally integrable
function \(\Theta\). The identity
\(\widehat T(f)=\int_A \Theta(X)f(X)\,d\mu(X)\) holds for every Schwartz–Bruhat
test \(f\), for the invariant pairing, additive character and additive Haar
measure of the statement.

The proof applies `lieAlgebraSubgroupFourierRegularityReduction` using
`subgroupCompactHoweFiniteness`, `lieAlgebraSubgroupRegularOrbitalDensity`,
and `lieAlgebraConjugationDomain`. The domain theorem places the support in
a clopen invariant domain contained in the saturation of a larger compact
set. On each compact open additive subgroup, Fourier transforms of tests
supported there are invariant under translation by its annihilator. On
those lattice-invariant tests, Howe finiteness and regular orbital density
express \(T\) as a finite linear combination of regular subgroup orbital
distributions. Local summability on those orbits gives a density on the
compact open subgroup. These local densities give the global density and
the identity for every test.

This follows the proof of the local summability clause of Harish-Chandra's
Theorem 4.4 in *Admissible Invariant Distributions on Reductive p-adic
Groups* (1999), §4. Corollary 4.2 gives the finite-dimensional orbital
approximation in the full-group setting and Lemma 4.3 supplies the
conjugation domain. The Lean proof uses subgroup orbital distributions and
subgroup density to carry out that argument for \(\Gamma\).
