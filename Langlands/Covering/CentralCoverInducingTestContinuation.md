# Meromorphic tests of twisted inducing sections

`coverInducingTestContinuation` tests the nested constant term of a finite
meromorphic combination of covering inducing sections. If the tested
parabolic is contained in the inducing parabolic, the parameter twist
factors out of the radical average and the norm-one Levi pairing as a
single height power at the external argument. Each fixed unweighted
pairing converges absolutely by the compact radical quotient, moderate
growth, and rapid cuspidal decay. The scalar function is therefore the
product of an entire height power and a finite meromorphic sum. The
nested term is zero when the tested parabolic lies outside this range.

`coverInducingTestContinuation_factorized` also identifies the pairing at
every parameter with the sum of the individual twisted nested pairings
weighted by their coefficients. This identity lets the source and target
translation equations use the same subtracted function.

This continuation is for the inhomogeneous term of the scalar cuspidal
equations in Bernstein and Lapid, *On the meromorphic continuation of
Eisenstein series*, §§6.2 and 8.4.
[Journal article](https://doi.org/10.1090/jams/1020)
