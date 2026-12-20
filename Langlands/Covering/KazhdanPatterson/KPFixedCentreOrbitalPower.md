# Regular power tests with a fixed orbital pair

`KPTraceCoverData.HasOrbitalPowerTensor` combines the matching condition of
`HasEllipticMatchingFactors` with the test and unit conditions for a restricted
product. For a finite set $Y$ and a finite place $i$, the factors are locally
constant at the finite places. After central averaging they match pointwise
on $Y$, match orbitally elsewhere, and form tame unit pairs at finite places
outside $Y\cup\{i\}$. At some common place in $Y$ both averages have regular
elliptic support. The definition is internal to the product comparison.

`HasOutsideUnits.exists_orbitalPowerTensor` takes $i\notin Y$. It assumes an
ordinary Schwartz–Bruhat test and a locally constant covered test giving a
local test pair at $i$ whose central averages match orbitally. It also assumes
compatible central characters, triviality of the ordinary character on the
positive real ideles, tame averaged tail units outside $Y\cup\{i\}$, rank at
least two and spherical orbital transfer. Fix the splittings and Haar measures.
For each finite place the proof first chooses the two nonzero trace scalars
from `exists_powerTraceFactors`. These choices work simultaneously for all
admissible tests at infinity with orbitally matching averages and all tuples
of Schwartz–Bruhat functions on the twisted covers on $Y$ supported on regular
powers with at least one factor supported on elliptic powers.

The proof assembles the functions supplied by the local construction on $Y$,
pulls the covered factors back through the twisted equivalences, and uses the
fixed pair at $i$, the given infinite factors and the tail units elsewhere.
`RealizesPowerTraces` records the distribution identities at every place in
$Y$. The prescribed elliptic factor gives the common support condition. The
fixed pair provides its own orbital matching, so spherical transfer is used
only for the tail. The construction imposes no supercuspidality condition on
the variable factors.
