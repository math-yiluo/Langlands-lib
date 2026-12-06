# Ordinary diagonalization of elliptic semisimple Harris points

`HarrisMultiplierOneEllipticDiagonalizationStatement` says that every elliptic semisimple
real point of the Harris group is conjugate by a multiplier-one point to a
point whose matrices in the signature charts are diagonal.

The signature-orthonormal eigenbasis theorem gives an invertible eigenframe
at each real place with a diagonal Gram matrix whose entries are `1` and
`-1`. At a definite place, positivity forces every entry to be `1`. At the
distinguished place, the Hermitian form permits at most one negative vector
in an orthogonal frame. Pulling back the last standard vector shows that
there must be a negative entry. The proof moves this entry to the last
position by a permutation matrix. The resulting eigenframe preserves the
standard signature form, and the placewise frames lift to a real Harris
point of multiplier one.

This diagonalization gives a representative for each ordinary conjugacy
class in an elliptic semisimple stable class. It uses the signature of the
Harris charts and the spectral definition of ellipticity.
