# Global data for the weak comparison at a finite place

`WeakGlobalization.WeakGlobalizationStatement` connects the three multiplicity
patterns in the weak local argument with the family tests on all generated
sums of the fixed degree. The ambient datum for the prescribed parameter
is simple, with repeated blocks. Other members of the family may be
multiplicity-free and their lifts may have two factors.

## Construction and arithmetic inputs

Start with [`LocalData`](WeakAssembly.md), the simple globalizations `A`,
and the [field and finite-place inputs](WeakPlaces.md) `H`. The first two
conclusions, `A.Assembled` and `H.FiniteTests`, are independent of any
choice of a global lift for the sum. They concern the actual multiset
`A.param`, its general linear and residual parts, its duality and degree,
its localization and its family of formal sums, the determinant character
and the two distinct finite-place conditions. In particular the prescribed
multiplicities determine the same sign presentation at the distinguished
place. The residual presentation uses their remainders modulo two.

`Infinity` specifies real data for the individual global classes. Since the
distinguished place is finite, all infinite places are used. The chosen
simple fibres have square-integrable images, expressed using a bounded
representative with finite centralizer in the indicated fibre. `pieces`
decomposes local GL blocks into Weil constituents, with `decompose` fixing
its values on the prescribed classes. The structural meaning of these
fibres and decompositions is supplied by the earlier simple theory.

* In Arthur's case the real constituents are distinct within each block.
  The rank counts planes twice and lines once. A plane of positive weight
  $p$ has sign $(-1)^p$ in the angular weight convention. Weights and
  differences must exceed a supplied cutoff. A higher-rank block has an
  isolated plane at every place. A rank-one block has a marked place where
  it is the only parent of the sign line. A further place is prescribed
  for each pair of rank-one blocks where exactly those two supply that
  line. This strengthens (6.3.6) for the quotient calculation explained in
  [WeakPacket](WeakPacket.md). These simultaneous simple globalizations,
  including the necessary central character compatibility, are inputs.
* For Mok the number of angular characters in each block equals the rank,
  and these characters are pairwise distinct both within and across blocks
  at every place. This is the separation in Proposition 7.3.1(ii).

## Comparison with the restricted family

`Infinity.spectrum` reads signs directly from the class codes and uses
these same decompositions. `FamilyTests` applies to any
[`RestrictedTrace.Setting`](../Real/RestrictedTrace.md) whose seed is the
constructed sum. The equality only matches the setting to the result of
assembly. It makes no assertion that a selected global lift exists. In
such a setting the first conclusion is the simple-block `Prescription` of
[WeakFamily](WeakFamily.md). Every generator comes from a prescribed index
because all original multiplicities are positive. Localization at the
distinguished place distinguishes the indices.

The remaining inputs for lifts are `ImageRules` and the multiplicity and
Borel action `Coordinates` for members with finite centralizer center.
They leave the type rules for simple local images and elliptic standard
sums, the opposite-type evenness rule and the torus and determinant
calculations open. The conclusion `Spectrum.Tests` extends `P.ArchTests`.
At degree $N$ a singleton generator is impossible. The exclusion of
competing simple local data for elliptic sums and the regular kernel test
for the other relevant sums each have a witnessing place in Arthur's
case and hold at every auxiliary place in Mok's case. No square-integrable
composite membership assertion about the chosen lift is needed.

## Components and the restricted comparison

`ComponentTests` takes sign presentations for the ambient and Levi
component groups on both sides of localization. It gives both distinguished
isomorphisms and the [comparison of the three summation sets](WeakComponents.md).
The index `Signs.X G c` can be used as the common `X` in `RestrictedComparison`.
For any selected local point one obtains its global preimage and Levi
coordinates on this very index set. Reindexing via the localization
equivalence leaves every admissible global test in `Z` available. In the
two exceptional cases the equivalence ranges over all components.

The `Packets` inputs specify real packets, restriction, local separation,
trivial pullbacks and distinct copies realizing the base labels. `Row`
computes the active parents of a given real constituent. Zero restriction
must imply the determinant equations with one scalar shared over the rows
at that place. The isolated constituents and the additional pair places
supply the singleton and pair conditions for these rows. Consequently
`Signs.Covers` holds for the Levi in both series and for the ambient
unitary parameter. This is precisely coverage by a choice of one member
at each place, with multiplication of evaluated labels given by addition
of bits. Local trace expansion and independence, transfer and the global
summed distribution identity are separate inputs. The construction uses
no subsequent local intertwining result.

## Sources

* J. Arthur, `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  p. 211 (4.5.16), p. 285 Assumption 5.4.1, pp. 317–327 Corollary 6.2.4,
  Proposition 6.3.1 and its proof, pp. 329–331 (6.3.12)–(6.4.2).
* C. P. Mok, `mok-1206-0882-v5`, SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`,
  p. 137 (5.7.23), p. 178 Assumption 6.4.1, pp. 192–203 Lemmas 7.2.1–2,
  Corollary 7.2.7, Proposition 7.3.1, Remark 7.3.2, Proposition 7.4.1
  and Remark 7.4.2.
