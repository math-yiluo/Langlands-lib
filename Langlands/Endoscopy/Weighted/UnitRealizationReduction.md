# Reduction of the realization of ordinary unit germs

The module `Langlands.Endoscopy.Weighted.UnitRealizationReduction` concerns the
four conjuncts of [`UnitRealizationStatement`](UnitRealization.md).

- `restrictedAvoidance : RestrictedAvoidanceStatement.{r}` proves the second one
  without further input.
- `compactValue_of` derives `CompactValueStatement.{r,m}` from
  `CompactTermsStatement.{r,m}` and `SplitRadiusStatement.{r}`
  ([LocalDeformation](LocalDeformation.md)) and from
  `LogChartEstimateStatement.{r}` ([LogCharts](LogCharts.md)).
- `orbitCharts_of` derives `OrbitChartsStatement.{u,v,r,s,e,m}` from
  `CompactValueStatement.{r,m}`, from `SignedBasisStatement.{e,r}` and
  `RestrictionStatement.{0,e,r}` ([BasisRestriction](BasisRestriction.md)) and
  from `OrbitRowStatement.{u,v,0,e}` ([ParabolicFaces](ParabolicFaces.md)).
- `unitGerms_of` derives `UnitGermsStatement.{u,v,r,s,e,m}` from
  `CompactValueStatement.{r,m}`, `OrbitChartsStatement.{u,v,r,s,e,m}` and
  `InducedDescentStatement.{u,v,r,s,e}` ([UnitSpecialization](UnitSpecialization.md)).
- `unitRealization_of` combines the four: it derives
  `UnitRealizationStatement.{u,v,r,s,e,m}` from the seven statements named
  above as hypotheses.

This file does not prove these seven input statements; they are hypotheses.
The other inputs are published theorems: the first conjunct
`OrdinaryShiftStatement` of `weightedShift` ([WeightedShiftProof](WeightedShiftProof.md))
and the first conjunct of `radialUniqueness`
([LogGermRigidityProof](LogGermRigidityProof.md)), which says that
`coordinateRadius` is a radius in the sense of `IsRadius`.
The levels `0` record that the Levi index type `W.diagram.Ambient` of a
`LeviDiagram` lies in `Type`.

## Compact values

Two general lemmas come first.

- `holder_span`: if every function of a set $G$ satisfies
  $\|f(a)-f(x_0)\|\le C_f\,d(a)^e$ near $x_0$, with one exponent $e$, then so
  does every element of the complex span of $G$. This is induction on the span,
  adding the constants and multiplying them by $|c|$ for scalar multiples.
- `chart_span_bound`: for a radius $d$ and a degree $D$,
  `LogChartEstimateStatement` gives an exponent $e>0$ depending only on the
  field and $D$. For a chart function $L.\mathrm{value}\circ b$ in
  `chartFunctions d D`, the bound $\|b(a)-b(1)\|\le B\,d(a)$ near one and
  $d(a)\to0$ give $b(a)\to b(1)$. The estimate of the chart at $b(1)$ then gives
  $\|L.\mathrm{value}(b(a))-L.\mathrm{value}(b(1))\|\le C B^e d(a)^e$ near one.
  `holder_span` extends this bound to the span.

`compactValue_of` works with the norm `LocalGalois.localNormedField F`, whose
topology is the given topology of $F$ by definition, the Borel σ-algebra,
`LocalGalois.localNormedField_ultrametric` and the properness of a locally
compact nontrivially normed field. Let $g$ be the compact expression with
`GenericEq S f g` and $g(1)=z$.

1. `SplitRadiusStatement` gives $t>0$ such that the split radius
   $d(a)=\|(a_i,a_i^{-1})_i-(1,1)_i\|$ is a radius and $d(a)^t\le$
   `coordinateRadius a` near one.
2. `CompactTermsStatement` gives $g'$ in the span of `chartFunctions d D` with
   $g=g'$ near one, in particular $g'(1)=g(1)=z$.
3. `chart_span_bound` gives $e>0$ and $C$ with $\|g'(a)-z\|\le C\,d(a)^e$ near
   one. Hence $g'(a)\to z$, and $f=g'$ on the general position locus near one
   gives the limit of $f$ along `𝓝[positions F S] 1`.
4. On that locus near one, $d(a)\le$ `coordinateRadius a`$^{1/t}$, so
   $$
   \|z-f(a)\|=\|g'(a)-g'(1)\|\le \max(C,1)\,
   \mathrm{coordinateRadius}(a)^{e/t}.
   $$

## Restricted avoidance

`restrictedAvoidance`: suppose $\chi_\alpha(t(b))=\chi_\beta(b)$ for all $b$,
with $\beta\in S$. The map $b\mapsto\chi_\beta(b)$ to $F$ is continuous and
takes the value $1$ at $b=1$. Since $1\ne-1$ in characteristic zero, it differs
from $-1$ near one. On the general position locus it differs from $1$. A unit
$x$ with $x=x^{-1}$ satisfies $(x-1)(x+1)=0$, so it is $1$ or $-1$. Both are
excluded near one in general position.

## Orbit charts

`WeightedDescent.RestrictedBases.inducedCoefficient_eq` proves the first part
of `OrbitChartsStatement`: for $L\le R$ and restricted bases $(x,y,q,c,d,\chi,\psi)$
for the basis sum $k_R$,
$$
\sum_B d_M^R(L,B)\,c_B(t(b))=k_R(b)\qquad\text{for every } b.
$$
The terms with $d_M^R(L,B)=0$ vanish on both sides. For the others, the field
`original` and `SignedBasisStatement` write $c_B(t(b))$ as
`onFlat (P.D.relative B) x (weight χ c (Q.t b))`. `RestrictionStatement`, with
the fields `flats`, `project`, `rho` and the restricted characters `restrict`
at $a=t(b)$, turns the left side into
`onFlat (P.D.relative R ⊓ (P.D.relative L)ᗮ) y (weight ψ d b)`. The field
`induced` and `SignedBasisStatement` identify $k_R(b)$ with the same expression.

`orbitCharts_of` proves the second part. Given `P.OrbitCharts shift γ H L` with
data $Q$ and $k$, the three components of `P.Specializes shift γ H L` are
obtained as follows.

1. **Descent of rows.** A nonzero $d_M^R(L,B)$ forces $B\le R$
   (`LeviSpaces.d_ne_zero_iff`). For $R\le H$ and shifted pairs in the span of
   `orbitRows P.D B H R (P.J R H) (P.J B)`, `OrbitRowStatement` gives
   $J_R^H(\gamma_R)=\sum_T d_{B}^{H}(R,T)\,J_B^T(\gamma_B)$ (`P.D.dFrom`).
2. **Slices and avoidance.** The slices are part of the hypothesis. For each
   of the finitely many triples $(R,B,\alpha)$ with $L\le R\le H$,
   $d_M^R(L,B)\ne0$, $B\ne\bot$ and $\alpha$ a root of $B$, the hypothesis
   gives a root $\beta$ of $Q$ with $\chi_\alpha\circ t=\chi_\beta$, and
   `restrictedAvoidance` gives $\chi_\alpha(t(b))\ne\chi_\alpha(t(b))^{-1}$ in
   general position near one. `Filter.eventually_all` and
   `Filter.eventually_all_finset` intersect these finitely many sets.
3. **Limits.** By `inducedCoefficient_eq` the function in the required limit
   equals, at every $b$, the compact expression with coefficients $k_R$ of the
   hypothesis. `CompactValueStatement` gives its limit
   $J_L^H(\eta_i)$ along `𝓝[positions F Q.roots] 1`.

## Unit germs

`unitGerms_of` takes separation of constants, compact values of all
deformations of generators, orbit charts for every proper term and the
stability of the span of generators.

- `CompactValueStatement` gives, for every generator and every $H$, the limit
  of the deformation in general position and the estimate with
  `coordinateRadius`, hence `W.Estimate shift coordinateRadius`. The compact
  value hypothesis itself supplies the compact expression of
  `W.CompactReduction`.
- The second part of the hypothesis `OrbitChartsStatement` turns each orbit
  chart into `P.Specializes`, and `InducedDescentStatement` then gives
  `W.Descends`. The limits it needs are those of the first item.
- Each `shift a` is linear and maps generators into the span, hence maps the
  span into itself.

These give `W.Realizes (W.form W.top) shift coordinateRadius`. The ordinary
shift recursion `OrdinaryShiftStatement`, applied with the radius
`coordinateRadius`, gives the expansion of every distribution of the span, with
constant term the unshifted value of the top form.

## Relation to the source

The statement page [UnitRealization](UnitRealization.md) locates the ordinary
deformation, the two-center argument and the unit specialization in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, II.1.5, II.1.7, II.3.2 and II.4.1. The proof above uses only the
abstract statements named here: the analytic estimates on charts, the signed
basis formulas, the descent of orbital rows and the specialization criterion.
