# The subgroup orbital measure in parabolic coordinates

For a finite-dimensional algebra over a nontrivially normed field of
characteristic zero, let \(M\) be the Levi algebra,
\(J\) and \(H\) the Levi and ambient stabilizers of \(X\), and \(K\)
the compact coordinate group. Let \(\Gamma\) be an open subgroup
containing the ambient commutators. The orbit cell on \(H\backslash A^\times\)
is the set of cosets with a representative in \(H\Gamma\).

`parabolicLeviCompactCell` consists of the pairs \((Jm,k)\) with
\(mk\in H\Gamma\). It is clopen. The parabolic point
\(k^{-1}(m^{-1}Xm+Z)k\) is the orbital point of \([m(1+z)k]\), where
\([m^{-1}Xm,z]=Z\). This equation has a solution in the upper corner
because \(X\) is ambient regular. The factor \(1+z\) is in \(\Gamma\),
and normality allows it to be moved past \(k\). Consequently membership in the
orbit cell depends only on \((Jm,k)\).

`map_parabolicOrbitalPoint_restrict_subgroup` assumes the ambient
orbital point map is a closed embedding and the unrestricted
parabolic measure identity holds. The image of the orbit cell
is measurable. Restricting the identity to this image gives the
same pushforward and scalar formula with the ambient measure restricted to
the orbit cell and the product measure restricted to its inverse image.
The ambient identity is the two-block unit-group form of the parabolic
reduction of orbital integrals in Harish-Chandra's *Admissible
invariant distributions on reductive \(p\)-adic groups* (1999),
§1.4, pp. 10–11. The subgroup restriction uses the idempotent realization
of the upper corner and the commutator calculation in
`IdempotentParabolicCommutator`.
