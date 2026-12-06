# Regular orbital density for large subgroups

For a finite-dimensional semisimple algebra \(A\) over a characteristic-zero
nonarchimedean local field, let \(\Gamma\subseteq A^\times\) be open, of finite
index and contain the commutator subgroup. The subgroup orbital integral of
a test function at \(X\) uses the restriction of the full quotient measure
on \(C_{A^\times}(X)\backslash A^\times\) to the image of \(\Gamma\).
`RegularSubgroupOrbitalVanishing` means that these integrals vanish at every
regular \(X\), for the compatible Haar and quotient measures and convergent
orbital integrals in `SubgroupOrbitalVanishingAt`.

`LieAlgebraSubgroupRegularOrbitalDensityStatement` says that every
\(\Gamma\)-invariant distribution annihilates each test with this vanishing
property. The field and algebra universes are independent.

This is the subgroup analogue of Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups*, notes by DeBacker and Sally, 1999,
Theorem 3.1, printed p. 17. It uses the subgroup orbits relevant to the
subgroup form of Theorem 4.4, printed pp. 30–31.
