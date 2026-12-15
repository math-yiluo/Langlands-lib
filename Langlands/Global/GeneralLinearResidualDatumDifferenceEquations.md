# Simultaneous height difference equations from packet detection

`exists_datumProfilePairing_differenceEquations` starts with an irreducible
summand in the canonical realization, a finite induced constituent presentation
and `HasHigherPacketDetection`. It obtains one detecting datum with at least
three blocks, a section, an algebraic vector and a smooth compactly supported
profile with nonzero pairing. The detecting blocks have presentations with
irreducible admissible components. At almost every finite place $v$, the same
pairing annihilates the standard Hecke differences for **all** smooth compactly
supported profiles. The eigenvalues subtracted in these differences come from
the union of the spectra of the given inducing blocks.

For an entry of detecting block $j$, the vector `datumHeckeShift` is
$\log(q_v)$ times the projection of $e_j$ along the vector of block sizes
onto the hyperplane of coordinate sum zero. To justify this formula,
`surjective_datumHeight` realizes arbitrary real heights by scalar matrices in
the Levi. On a block of size $n$, take a positive idele of absolute value
$\exp(x/n)$, using `absoluteValue_scalarRoot` to normalize the degree of the
field. Its determinant has log norm $x$. Applying the contour identity at
points with the basis vectors as heights shows that the Mellin displacements
map to exactly these projected shifts (`IsDatumPacketContour.exists_displacements`).

The proof combines `exists_datumProfilePairing_heckeRelations` with
`eventually_datumContourSpectrum`. It chooses spectral presentations of the
detecting blocks by finite slice existence, intersects the two cofinite sets
and uses the computed displacements in the Hecke profile. The conclusion
is a system of difference equations and makes no claim that its solutions
already give a Speh datum.
