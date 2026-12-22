# Changing auxiliary data on finite and adelic tests

Arthur, *A stable trace formula I*, §4, pp. 62–64, especially (4.5),
describes the character factors associated with changes of auxiliary
data. As in `SetupChange`, use a homomorphism $m$ of the second auxiliary
group to the first over the same endoscopic group. Keep the source
levels, central character and ordinary orbital data fixed. In the
following formulas $\chi_v$ is the character in the **new over old**
ratio of factors, evaluated on the second auxiliary group. An unchanged
embedding under pullback uses the trivial character.

`TransferSetup.WeightedPullback` specifies the local linear operators
by the function formula
\[
   (W_v g)(y)=\chi_v(y) g(m_v(y)).
\]
At infinity one uses all $m_v$ simultaneously and the product of the
characters on arbitrary joint smooth tests. Existence of these operators
on the spaces with the two prescribed central characters is an input.
Outside finitely many places the second level maps into the first,
$\chi_v$ is trivial on the second level, and the inverse image of the
first level times its prescribed central torus lies in the corresponding
product for the second group. `units` proves that pullback takes the
reference test to the reference test there, by its values on the level
and vanishing off that product.

`TransferData.AuxiliaryComparison` takes as inputs that both normalized
transfer factors and normalized stable orbital integrals transform by
the displayed multiplier on the strongly regular rows. At infinity the
stable integral hypothesis is joint. The map on rows uses
`Realization.Auxiliary.StronglyRegularStatement`. The character, the
factor law and the stable orbital laws, including the choice of compatible
measures, are local comparison data.

`localMatch` combines the finite comparison of `SetupChange` with
`InfiniteData.match_of_comparison_ne_zero` at infinity. Nonvanishing
follows from the character taking values in complex units. Given the
local transfer and fundamental lemma hypotheses for each setup, this
implies preservation of the stable kernel. Tensor transport proves
`atPlaces` and `adelic` for all tests with no choice of decomposition.
The finite set must contain both exceptional sets. On adelic tests the
source map is the identity on the local tests. The lemma
`PlaceTests.Source.identification_adelic` identifies its adelic
action with the canonical change of exceptional set.
`transpose` compares pullbacks of stable linear functionals along the
two transfer maps.
