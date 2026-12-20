# Detection by an averaged elliptic power factor

`KPTraceCoverData.IsEllipticPowerFactor` describes a function on a finite
factor of the adelic cover. Choose a local splitting on the twisted cover,
a Haar measure there, a central Haar measure in the restricted product
coordinates and two Schwartz–Bruhat functions $u,y$ in the twisted
coordinates. The given function must be the central average of the
pullback of $y$ with the prescribed central character. The support of $u$
lies over regular elliptic powers, and the trace of $y$ on every genuine
admissible representation equals a fixed scalar times the trace of $u$.
Thus a nonzero trace of $y$ implies a nonzero trace of $u$. The definition
allows the scalar to be zero. It places the power support condition on
$u$ alone, since central translation can change the power locus.

`detectingEllipticPair` constructs a detecting pair with this condition
at any ordinary discrete series place distinct from the supercuspidal test
place. It assumes given local models with fixed-centre character lifting,
compatibility of the central characters and triviality of the ordinary
idele character on the positive real ideles. The source hypothesis at the
chosen place is `HasKPAuxiliaryDiscreteSeries`, allowing an essentially
square-integrable model. The chosen place need not be the designated
auxiliary place of the detecting pair.

Use `exists_detectingEllipticPower` to find $u$ with nonzero target trace.
Since elliptic powers are regular, `exists_cuspPowerFactors` gives matching
local factors with elliptic support of their averages. The ordinary trace
is a nonzero multiple of the target trace. The covering part of
`RealizesPowerTraces` provides $y$ and the trace identity for all genuine
admissible representations.
