# Rational Hilbert–Mumford over a finite field

`FiniteFieldRationalHilbertMumfordStatement` gives the finite-field case of
the rational Hilbert–Mumford criterion for a connected reductive group
acting linearly on a finite-dimensional vector space. If the orbit closure
of a rational vector over the algebraic closure contains zero, a
cocharacter over the ground field contracts the vector to zero.
The closure is taken of the scheme orbit map image. Over the algebraic
closure, the acting group's rational points are dense because it is of
finite type, so the closure is also the closure of the geometric orbit.

`HasRationalLaurentContraction` expresses the limit by the vanishing of the
nonpositive Laurent coefficients of its orbit along the cocharacter. The
condition says that the orbit curve on the multiplicative group extends
to the affine line with value zero at the origin.

For a nonzero vector, apply the perfect-field rationality consequence in
Bate, Martin, Röhrle and Tange to the singleton vector and the closed
invariant subset \(\{0\}\). A finite field is perfect, and for the zero
vector the trivial cocharacter suffices. [*Closed orbits and uniform S-instability in geometric invariant theory* (2013), Remark 4.10(iii), p. 3659](https://rtange.github.io/research/git.pdf#page=17).
