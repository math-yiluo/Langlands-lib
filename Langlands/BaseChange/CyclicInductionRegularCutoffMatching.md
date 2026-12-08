# Regular transfer after a restriction coefficient cutoff

Fix a nonarchimedean local field \(F\) of characteristic zero and a
finite cyclic extension \(E/F\) with the \(F\)-module topology. The
data include a restriction basis, a unitary norm-kernel character, a
nonzero sign eigenvector, and Haar measures on \(\mathrm{GL}_m(E)\)
and \(\mathrm{GL}_{md}(F)\).
For a transfer-compatible upper Schwartz–Bruhat test and a regular
semisimple lower matrix \(\delta\),
`cyclicInductionRegularCutoffMatching` constructs a new upper test
supported on regular restrictions, together with a regularly supported
matching lower test. The new upper test has support contained in the
original support. It retains the original values at every upper matrix
whose restriction has the same characteristic coefficients as \(\delta\).

Separability defines an open subset of the lower coefficient space.
Choose a clopen neighborhood of the coefficients of \(\delta\) in
that subset and multiply the upper test by its pullback indicator.
The indicator is constant along each upper conjugacy class. The two
upper orbital integrals in the compatibility identity are multiplied
by the same indicator, since their restrictions are conjugate.
Regular transfer for the resulting upper test applies by
Henniart–Herb, Theorem 3.8(ii).
