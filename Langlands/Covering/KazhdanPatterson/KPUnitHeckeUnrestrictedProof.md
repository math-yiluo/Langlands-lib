# Tame unit orbital transfer for the Kazhdan–Patterson cover

`kpUnitHeckeUnrestricted` proves `KPUnitHeckeUnrestrictedStatement`. For a
characteristic-zero nonarchimedean local field with a primitive $n$th root of
unity and $|n|_F=1$, it gives the spherical unit identity with the two Weyl
normalizations in `KPUnitHeckeComparison`. It applies in arbitrary rank, for
either orientation of the Hilbert pairing and an injective complex character of
the roots of unity. There is no further coprimality condition.

## Reduction to cyclic induction

`kpUnitHeckeUnrestricted_of_tameCyclicUnit` reduces the comparison to cyclic
unit matching at elliptic principal units. Its descent and character calculation
incorporate the Weyl factors and the sign of the second transfer factor. To prove
its premise, fix the extension $E/F$ of degree $d$, generator $\sigma$, character
$\kappa$ and basis appearing in `KPTameCyclicUnit`. The common uniformizer and
norm kernel give the unramified facts in `kpTameCyclicUnramified`, including
triviality of $\kappa$ on units and the residue cardinality relation. The proof
establishes matching for **every** element with regular semisimple restriction,
for all Haar measures normalized to give both integral subgroups mass one.

## Rank one

Off determinant order zero both orbital integrals vanish by `kpUnit_match_off_zero`.
At order zero the source element is an integral unit, since a rank-one matrix is
the scalar given by its determinant. By `cyclicInductionResidueGenerators` there
is a unit $\delta$ such that $\delta$ and $\delta^2$ have irreducible reduction
after restriction. `kpTameCyclicResidueMatch` gives regularity and matching
throughout this locus by evaluating the orbital integrals on integral orbits.

Now `kpTameCyclicRankOneCharacter` at $\delta$ gives a character $\chi$ such that
a unit $x$ with regular restriction matches precisely when
$\chi(x)=\chi(\delta)$. Applying this at $\delta^2$ forces $\chi(\delta)=1$.
For some $i$, $x(\delta^i)^{-1}\delta$ also has irreducible residual restriction.
Matching there implies $\chi(x)=1$, as desired.

## Induction and normalization

Strong induction on the source rank allows the sign eigenunit to vary with the
rank. In rank $m>1$, `kpTameCyclicNonelliptic` applies the lower-rank identities
to obtain matching at nonelliptic source elements. `kpTameCyclicHigherRank`
then gives full matching by the cyclic spectral criterion and the unit trace
calculation. Finally the proof chooses Haar measures normalized by the compact
open integral subgroups and specializes to the elliptic elements in the reduction.
The comparison uses local cyclic induction and does not assume the
Kazhdan–Patterson trace comparison or a correspondence derived from unit transfer.
