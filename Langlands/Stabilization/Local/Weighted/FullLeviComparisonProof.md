# Stability and comparison for the full Levi

The theorem `fullLeviComparisonLaws` proves `FullLeviComparisonLaws` from the
module `FullLeviComparisonStatement`. That statement is the case
$\tilde M=\tilde G$ of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.6, II.1.10 and II.1.16. The proof works on compact
test representatives. For the two measured conclusions it unfolds
`measuredValue` in the Haar coordinates `HaarLine.distCoord` and
`HaarLine.testCoord`. The endoscopic row uses
`endoscopicIntegral_transfer` from the module `WeightedQuotientProof`.

## The invariant row

The family of proper Levi terms is indexed by `Empty`, so the correction sum
in `weightedDifference` is empty and the difference is `fullLeviJ X`. This map
sends a distribution $T$ to $f\mapsto T(\mathrm{cl}(f))$, where $\mathrm{cl}$ is
the class map `X.tests.classOf`. By definition this class map is the quotient
map by the compact kernel of `sourceChart X`. A test in that kernel therefore
has class zero and is sent to zero. This is the kernel hypothesis required by
`equivariantWeighted`. The descended map is the identity. The quotient map is
surjective, so it suffices to compare both sides on the class of a compact test
$f$, and there both sides equal $T(\mathrm{cl}(f))$.

## The stable row and measured stability

`fullLeviStable X` is `stableWeighted` with an empty family of smaller data. Its
subtracted `endoscopicWeighted` sum is empty, so `simp` reduces it to the
identity.

To prove `MeasuredStability X X R (stableSourceGeom X R) (fullLeviStable X)`,
take a measured input $\delta$ and a measured test $f$ whose coordinate
$\mathrm{testCoord}(f)$ lies in the stable kernel
`stableKernel X.tests (sourceRows X R)`. For the identity map,
`measuredValue` evaluates the distribution $\mathrm{distCoord}(\delta)$ at
$\mathrm{testCoord}(f)$. This distribution lies in `stableSourceGeom X R`. Its
second component places it in `stableDual X.tests (sourceRows X R)`, the dual
annihilator of the stable kernel. Hence the value is zero.

## The endoscopic row

The private lemma `term` treats one datum $e$ that is elliptic with nonzero
center index $m$. The ambient family in `fullLeviTerm e` is indexed by `Unit`,
so the sum in `endoscopicWeighted` has the single term
`endoscopicFactor e.datum.IsElliptic m m • e.transfer.dualMap.comp LinearMap.id`,
where $m$ is `matrixCenterIndex e.datum`. By
ellipticity, `endoscopicFactor` is the quotient $m/m$, which equals $1$
because $m\neq0$. The term is therefore `e.transfer.dualMap`, the transpose of
test transfer. This proves the first conclusion.

Applying the lemma at every index shows that `weightedFamilySum` with the terms
`fullLeviTerm (E i)` is, by definition, `leviTransferSum`, which is $T$ in the
statement. The kernel inclusion
$\ker T\subseteq\ker(\mathrm{weightedFamilySum})$ needed by
`endoscopicIntegral_transfer` thus holds with equality. That lemma gives
$J(Td)=\mathrm{weightedFamilySum}(d)=Td$ for every tuple $d$ of stable geometric
distributions, the second conclusion.

## Measured agreement under geometric coverage

Assume `sourceGeom X ≤ LinearMap.range T`, a hypothesis of the statement of
the form given by the distribution transfer of MW I.5.7. Let $\delta$ be a measured input and $f$ a
measured test. The distribution $\gamma=\mathrm{distCoord}(\delta)$ lies in
`sourceGeom X`, so $\gamma=Td$ for some $d$. The second conclusion then gives
$J\gamma=\gamma$. Evaluating at $\mathrm{testCoord}(f)$ gives the equality of
`measuredValue` for $J$ and for the identity, which is
`MeasuredAgreement X X (sourceGeom X) J LinearMap.id`.
