# Ellipticity of the full Iwahori rotation coset

Waldspurger defines the rotation \(\zeta\) in *Sur les intégrales orbitales
tordues pour les groupes linéaires : un lemme fondamental*, IV 1 (printed
p. 862). In V 9 (printed p. 874), he uses that \(\zeta I\) consists of
elliptic elements, where \(I\) is the standard Iwahori subgroup. The
declaration `iwahoriRotationElliptic` proves regular ellipticity for this
coset over a characteristic-zero nonarchimedean local field.

An element of \(I\) has an integral lift \(J\) whose residue is upper
triangular and whose determinant is a unit. The integral rotation
matrix is a diagonal matrix times the cyclic permutation matrix.
Its weights are \(1\) except for the last, which is the uniformizer
\(\varpi\). Multiplying \(J\) by this rotation shifts each row up by one
and puts \(\varpi\) times the first row at the bottom. The residue is
strictly upper triangular, so the characteristic polynomial reduces
to \(X^n\). The determinant is \(\varpi\) times a unit.

These two facts give the Eisenstein criterion over the valuation ring.
Gauss's lemma gives irreducibility over the field. In characteristic
zero the irreducible polynomial is separable, giving regular
ellipticity.
