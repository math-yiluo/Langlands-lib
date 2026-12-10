# Entire regularization of selected-place intertwining integrals

The scalar integral over the selected places in the Euler factorization of
Kazhdan and Patterson, *Metaplectic forms*, §II.1, pp. 109–110, includes
all infinite places. The finite-place calculation in Proposition I.2.3(b),
p. 63, makes the local intertwining integral a Laurent polynomial after
multiplication by the inverted-root reciprocal L-factors. The archimedean
calculation in Proposition I.6.1, pp. 101–102, gives a holomorphic
regularized value for the same product of local normalizations.

`KPStarSelectedEntireContinuationStatement` expresses the resulting
selected-place input for a compact-finite flat star average in the KP
adelic model. Outside the selected set the section is spherical and the
two translating elements lie in the lifted tame levels. The reciprocal
factors at the selected finite places and at infinity produce an entire
numerator. Its agreement with the regularized selected-place integral is
required on a sufficiently far right subchamber. The selected set may
contain a prescribed finite set of places.

The finite-place Laurent polynomial calculation is formalized in
`kpIntertwiningRationality`. For the double-cover real rank-one case,
Kudla, Rapoport and Yang, *Derivatives of Eisenstein series and Faltings
heights*, Proposition 14.1(iii), pp. 945–946, compute the integral for
genuine weights in the \(3/2\bmod 2\) class. The formula gives an entire
quotient by \(\Gamma(s)\). Angle reflection yields the other weight
class, and compact-finite sections are finite Fourier sums. Pantano,
Paul and Salamanca-Riba, *The Omega-Regular Unitary Dual of the
Metaplectic Group of Rank 2*, §5.2, equations (5.16)–(5.26), give the root-subgroup reduction
and the Gamma quotient for both genuine weight classes. Applying
these calculations here requires identifying the local parameters,
characters and measures of the selected integral.
