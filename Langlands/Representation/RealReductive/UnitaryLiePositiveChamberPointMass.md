# Point mass of the positive chamber collision distribution

Fix an ordered chamber that contains an angle whose signs agree strictly
with the signature. The collision distribution \(T\) then depends only on
the restriction of a test to the positive semidefinite cone.
`unitaryLiePositiveChamberMass` is the cutoff coefficient at the cone
trace covector. For such a chamber,
`unitaryLieChamberCollisionDistribution_eq_positiveChamberMass` proves
that \(T(F)=F(0)\) times this coefficient for every compact smooth matrix
test \(F\).

Choose a regular positive diagonal trace covector \(\ell\) and a compact
scalar test \(\psi\) equal to one at zero and on the image of the support
of \(F\). On the positive cone the fixed compact test \(\chi\) represents
\(\psi\circ\ell\). By `UnitaryLieChamberCutoffMoments`, every positive power
of any real covector multiplied by \(\chi\) pairs to zero. The entire
exponential pairing from `FixedSupportExponentialTests` then gives
\(T(\chi e^{i\xi})=T(\chi)\) for every real covector \(\xi\).
`LocalizedDistributionPointMass` applies Fourier inversion to conclude
that \(T(\chi F)=F(0)T(\chi)\). On the cone \(\chi F=F\), and the
scalar cutoff calculation identifies \(T(\chi)\) with the cutoff
coefficient for \(\ell\).

Repeating the pairing with a representative of a scalar cutoff for any
positive covector shows that all these coefficients agree, including the
one for the cone trace. `tendsto_unitaryLiePositiveChamberMass` combines
this equality with the existence of the chamber limit.
