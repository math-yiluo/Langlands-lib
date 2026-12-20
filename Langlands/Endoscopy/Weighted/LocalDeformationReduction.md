# Compact reduction, split radius and separation in the local weighted deformation

The module `Langlands.Endoscopy.Weighted.LocalDeformationReduction` proves
three of the four assertions of `LocalDeformationStatement` (module
`Langlands.Endoscopy.Weighted.LocalDeformation`): `CompactTermsStatement`,
`SplitRadiusStatement` and `PairedSeparationStatement`. It also derives the
fourth, `LocalRealizationStatement`, from `ChartRealizationStatement` (module
`Langlands.Endoscopy.Weighted.LogCharts`). The theorems `localRealization_of`
and `localDeformation_of` take `ChartRealizationStatement` as a hypothesis,
and this file does not prove it. The sources and conventions are on the page
of the statement. They are Arthur, *The local behaviour of weighted orbital
integrals*, §§5–6, and Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1 and II.4.

## Compact outer integrals

`compactTerm_chart` handles one element $f$ of `compactTerms F I D`. The
element is given by a chart $L$, a reindexing $j$ of the split parameters,
a compact space $Y$ with finite measure $\nu$, and a factor $u(a,y,x)$ that
is locally constant at every $(1,y,x)$ with $x\in K$. Write
$b(a)=\mathrm{splitParameters}(a)\circ j$ and let
$d(a)=\lVert \mathrm{splitParameters}(a)-\mathrm{splitParameters}(1)\rVert$
be the sup-norm distance. The proof has four steps.

1. *Uniform neighbourhood.* Near $(1,y,x)$ the hypothesis gives
   $u(a,y',x')=u(1,y,x)$. At $a=1$ it also gives $u(1,y',x')=u(1,y,x)$, so
   $u(a,y',x')=u(1,y',x')$ near $(1,y,x)$. The product $Y\times K$ is
   compact. `IsCompact.eventually_forall_of_forall_eventually` then gives a
   neighbourhood $U$ of $1$ such that $u(a,y,x)=u(1,y,x)$ for all $a\in U$,
   $y\in Y$ and $x\in K$.
2. *Finite partition.* Put $\Psi(y)=\mathbf 1_K\,u(1,y,\cdot)$. The same
   compactness argument, applied to $K$ at a fixed $y$, shows that $\Psi$
   is locally constant on $Y$. Since $Y$ is compact, $\Psi$ has finite range
   (`IsLocallyConstant.range_finite`). Its fibres are open and hence
   measurable.
3. *New tests.* For each $y$ the function $u(1,y,\cdot)$ is locally
   constant near every point of $K$. So $\psi=\Psi(y)$ is continuous on
   $K$, measurable as a piecewise function on the closed set $K$, and
   bounded on $K$. Multiplying the test of $L$ by $\psi$ gives a chart
   $L'$. All other data of $L'$ are those of $L$, so the degree bound and
   `Nonvanishing` at $b(1)$ carry over. Each coordinate of $b(a)-b(1)$ is a
   coordinate of
   $\mathrm{splitParameters}(a)-\mathrm{splitParameters}(1)$. Hence
   $\lVert b(a)-b(1)\rVert\le d(a)$, and $a\mapsto L'.\mathrm{value}(b(a))$
   lies in `chartFunctions d D` with constant $1$.
4. *Evaluation.* For $a\in U$ the inner integrand on $K$ for $y$ is the one
   for the test $L.\varphi\cdot\Psi(y)$. Therefore
   $f(a)=\int_Y c_{\Psi(y)}(a)\,d\nu(y)
   =\sum_{\psi}\nu(\Psi^{-1}\psi)\,c_\psi(a)$, where $c_\psi(a)$ is the
   chart value for the test $L.\varphi\cdot\psi$ and the sum runs over the
   finite range of $\Psi$.

`compactTermsReduction` proves `CompactTermsStatement`. It extends step 4
from generators to the span by induction, because eventual equality near
one respects sums and scalar multiples. The proof does not use the
ultrametric hypothesis of the statement.

## Split radius

`splitRadius` proves `SplitRadiusStatement`. Let
`Langlands.HarmonicAnalysis.haarAbsoluteValueComparison` provide $t>0$ with
`residueNormalizedAbsoluteValue F x` $=\lVert x\rVert^t$ for the norm of
`LocalGalois.localNormedField F`. This $t$ does not depend on $I$. The
distance $d$ is continuous because the coordinates and their inverses are
continuous on units. Also $d(1)=0$, so `IsRadius d` holds. Near one, every
coordinate satisfies $\lVert a_i-1\rVert<1$. The norm is ultrametric by
`LocalGalois.localNormedField_ultrametric`, so $\lVert a_i\rVert=1$ and
$\lVert a_i^{-1}-1\rVert=\lVert a_i-1\rVert$. Every coordinate of
$\mathrm{splitParameters}(a)-\mathrm{splitParameters}(1)$ therefore has norm
at most
$\bigl(\sum_i\lVert a_i-1\rVert^t\bigr)^{1/t}=\mathrm{coordinateRadius}(a)^{1/t}$.
Hence $d(a)^t\le\mathrm{coordinateRadius}(a)$.

## Paired separation

`pairedSeparation` proves `PairedSeparationStatement`. Separation on the
source is `Langlands.Endoscopy.Weighted.LogGerm.constantSeparation`. For the
target, `twistPullback` gives the continuity of `torusMap D` and a
`RootPullback`. The third assertion of `logPullback` then pulls
`HasConstantTerm` back along `torusMap D`. Suppose a constant $c$ agrees in
general position with an element of `positiveSpan F S'`. Then the constant
function has constant term $0$ on the target. By pullback it has constant
term $0$ on the source, so $c$ agrees in general position with an element
of `positiveSpan F S`. Source separation gives $c=0$.

## Local realization

`localRealization_of` proves `LocalRealizationStatement` from
`ChartRealizationStatement`. It equips $F$ with `LocalGalois.localNormedField`
and the Borel σ-algebra. The norm is ultrametric, and it is proper by
`ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace`. Let
$d$ be the split radius.

- `WeightedDescent.CompactReduction` and `compactTermsReduction` give
  `WeightedDescent.InCharts shift d`: generic equality with a compact
  combination, composed with eventual equality to a chart combination,
  is generic equality with the latter. The limit condition is unchanged.
- `splitRadius` gives `IsRadius d`. `ChartRealizationStatement`, with
  separation, `ParabolicRows` and stability on generators, then gives
  `W.Realizes (W.form W.top) shift d`.
- Near one $d^t\le$ `coordinateRadius`, so $d\le$
  `coordinateRadius`$^{1/t}$. A bound $C\,d^e$ becomes
  $C\,$`coordinateRadius`$^{e/t}$. Together with `W.form W.top = R`, this
  gives `W.Realizes R shift coordinateRadius`.
- `ordinaryShift_of logarithmicDescent` (module
  `Langlands.Endoscopy.Weighted.WeightedShiftProof`) is applied with
  `IsRadius coordinateRadius` from `radialUniqueness`. It gives the
  expansion with unshifted value for every element of `W.space`.

`localDeformation_of` combines the four results into
`LocalDeformationStatement` under the same hypothesis.
