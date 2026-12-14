# Matched Cartan wall coefficients for tempered representations

Let the group satisfy `IsConnectedRealPoints` and equal its zero group.
Take a compact rank-one wall point $b$ for a real root in a theta-stable
Cartan and an irreducible tempered representation with regular character
$\Theta$. Assume its infinitesimal character has the given parameter, real
and nonzero on all normalized coroots. Fix sorted weight bases on both sides
with real regular chamber elements and weight bases defining the half sums.

`exists_matchedWallCoefficients_of_tempered` gives one coefficient family
$c$ satisfying `HasMatchedWallCoefficients` for the supplied character
transported by `fullSliceEquiv`. In the notation of
[SchmidCartanCoefficientTransfer](SchmidCartanCoefficientTransfer.md), the
compact chamber numerator is the sum with coefficients $c_w$ near the wall
on the positive compact ray. For all positive split parameters and wall
variables near zero, the split chamber numerator uses only negative normal
rates, with coefficients $i A'(0)(c_w-c_{ws})/B'(0)$.

The proof takes the common trace representative from
[TemperedTraceCentralGerms](TemperedTraceCentralGerms.md) and applies the
coefficient transfer theorem to it. `HasMatchedWallCoefficients.congr`
transfers both identities to any function agreeing on the regular set.
For the compact formula one intersects with the regular half-ball of
[SchmidCartanCayleyExpansion](SchmidCartanCayleyExpansion.md). For the split
formula one shrinks only the wall neighborhood by the radius of the tube in
[RealCartanSplitWallTube](RealCartanSplitWallTube.md). This preserves the
entire range of positive split parameters.
