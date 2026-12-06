# Semisimple descent of regular subgroup orbital density

Let \(A\) be a finite-dimensional semisimple algebra over a
characteristic-zero nonarchimedean local field, and let \(\Gamma\)
be an open finite-index subgroup of \(A^\times\) containing its
commutators. Assume regular subgroup orbital density for every
semisimple algebra of strictly smaller dimension over the field.
`lieAlgebraSubgroupSemisimpleDescent` proves
`LieAlgebraSubgroupSemisimpleDescentStatement`. Every point outside
the central nilpotent translates has a clopen \(\Gamma\)-invariant
neighborhood on which \(\Gamma\)-invariant distributions annihilate
tests with regular subgroup orbital vanishing.

The point lies in a clopen slice inside a smaller semisimple
centralizer algebra \(B\). The slice has a clopen \(\Gamma\)-saturation.
The pullback \(L\) of \(\Gamma\) in \(B^\times\) is open and of finite
index and contains the commutators of \(B^\times\). The principal
averaging formula factors the pullback of a \(\Gamma\)-invariant
distribution into integration in the \(\Gamma\) coordinate and an
\(L\)-invariant distribution on the slice. The first-coordinate
average of a preimage of the given test satisfies regular \(L\)-orbital
vanishing after extension by zero, by
`regularSubgroupOrbitalVanishing_of_principalSliceAveraging`.
Smaller-algebra density therefore gives local annihilation.

`lieAlgebraSubgroupDensityOffCentralNilpotent` combines these local
conclusions for tests vanishing on all central nilpotent translates.
Such a test has compact support covered by finitely many of the
clopen domains. Cutting off on each domain and its complement
preserves regular subgroup orbital vanishing, so the clopen gluing
argument gives annihilation of the test.

The subgroup argument is derived from the full-group semisimple
descent in Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups* (1999), Lemma 3.9 and Corollary 3.10, printed
pp. 23–26. It supplies the corresponding descent step for a subgroup
version of Theorem 4.4, printed p. 31.
