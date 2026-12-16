# Prescribing smooth orbital integrals

`KPTraceCoverData.interpolate_powerOrbitalIntegrals` concerns one block,
$r>1$, `KPMezoAssumptionOne`, and a family of rational lifts of powers
with distinct projected rational conjugacy classes. Suppose that on each
centralizer quotient a nonzero measure is given whose orbital pushforward
is finite on compact sets. For every finitely supported complex function $w$
on the index set there is a single smooth compact anti-genuine cover test
whose orbital integrals are exactly $w$. In particular one can prescribe
one integral to be $1$ and every other integral to be $0$, even for an
infinite family. The test belongs to `IsCoverTestFunction` and the result
does not impose a specified level or compact type.

This gives a smooth form of the orbit isolation used for the central
coefficient comparison in Mezo, *Comparisons of general linear groups and
their metaplectic coverings II*, p. 571. The proof here is an internal
duality argument. `KPGenuineOrbitFamily.orbitalValues` maps continuous compact
tests linearly to finitely supported functions. Compactness of the support
bounds the set of projected classes met, and the measure hypothesis gives
integrability on each quotient. For any subspace of tests, if some $w$ lies
outside its image, `Submodule.exists_le_ker_of_notMem` supplies a linear form
vanishing on that image and nonzero on $w$. Its values on the coordinate
vectors give a possibly infinite coefficient family. Evaluation on orbital
values is the corresponding weighted sum, finite for every test individually.
Thus `KPGenuineOrbitFamily.interpolate` applies whenever no nonzero coefficient
family annihilates the tests. For smooth compact anti-genuine functions this
follows from `powerOrbitVanishing_of_smooth` and `PowerOrbitVanishing.eq_zero`.
