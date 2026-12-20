# Pure tests for the two restricted global distributions

`Langlands.Endoscopy.Tempered.SimultaneousTestsStatement` gives the
pure-test part of the weak local intertwining argument. It is a finite
exceptional set construction for the product calculation of Arthur, *The
Endoscopic Classification of Representations*, §6.4, pp. 331–335, and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, arXiv:1206.0882v5, §7.4, pp. 203–208. The structures in
`Tempered.Simultaneous` describe the data needed to evaluate those products
on a fixed globalization. The theorem is conditional on local models and
local transfer. It proves neither a summed identity nor the local comparison
at the distinguished place.

## Which components and which lifts

Take an injection of the required index set $X$ into the global component
set. In the elliptic case use the elliptic range. In the two exceptional
cases use **all** components, by Arthur (4.5.16) and Mok (5.7.23). Reading
the elliptic subscript in Arthur (6.4.2) literally in all three cases would
lose this distinction. Compare Mok (7.4.5)–(7.4.6) and Remark 7.4.2,
which specifies that the elliptic range is empty in cases (2) and (3).
Use stable minus operator in `RestrictedComparison.Summed`. Reversing the
order of subtraction throughout a zero sum, as in comparing the two
displays in Mok §§5.7 and 7.4, makes no difference.

For each $i\in X$, `Lifts` fixes a normalizer lift $u_i$ and a semisimple
lift $s_i$ of this same component. `Localization` gives both localization
maps and their commuting squares with the component maps. `Place` uses
the localized $u_i$ for the operator and the localized $s_i$ for the
endoscopic datum. These maps need not separate the components locally.
The global diagram and the choices, including the localization of the
$L$-embedding in the unitary case, are inputs. Here the global parameter
is generic, so the Arthur element introduces no shift.

## Local data and normalizations

At each place `Space` fixes an allowed test type, its realization by
continuous compactly supported functions on a locally compact Hausdorff
group, a Haar measure and invariance under a specified set of outer
automorphisms. Use the admissible Hecke spaces in the application, including
local constancy where required, smoothness and the required finiteness under
maximal compact subgroups at infinity, and any restrictions of the global
identity. These further restrictions enter through the test types. The
construction requires that the indicated pure tensors be allowed together.
One can use an invariant subspace or realize tests by averaging first
(for example `outerAverage` for an involution). Use the same realization
and Haar measure in both calculations. The target has its own such data.

* For the operator value $O_{vi}(f)$, `Model` supplies a representation
  $\pi$, a commuting operator $R$ and the integrated action in finite
  trace coordinates. For each $f$ the image of $R\pi(f)$ lies in the
  span of the supplied vectors $b_j$, with biorthogonal coordinate
  forms $\lambda_j$. The block whose trace we take has entries
  $$
  M_{jk}(f)=\int f(y)\lambda_j(R\pi(y)b_k)\,d\mu_v(y).
  $$
  Integrability and identification with the coordinates of the integrated
  action are required. In the application take the sum over **occurrences**
  in the inducing packet, normalized induction and on each summand the
  normalized self-intertwiner multiplied by the extended pairing. This
  includes the compatible choice of extensions. The finite trace space may
  depend on $f$.
* For the stable value $E_{vi}(g)$, `Transfer` supplies a distribution
  evaluated on the realized target test with its target Haar measure.
  For each regular index $\gamma$, `Matches` requires
  $$
  \sum_j a_{\gamma j} O_{\delta_{\gamma j}}(f)
    =\sum_k b_{\gamma k} O_{\eta_{\gamma k}}(g).
  $$
  Here the $O_\delta$ are ordinary orbital integrals on the respective
  groups, formed on left centralizer cosets with $y^{-1}\delta y$.
  `Orbits` uses `LeviOrbitMeasure` for compatibility with the fixed Haar
  measure and requires integrability. Supply the regular classes, transfer
  factors and stable weights in the agreed normalization, including any
  discriminants. `descends` requires stability on these target orbital
  sums. The target distribution is specified independently of the source
  operator.

Thus `Place.pair` uses the geometric matching relation, the trace and the
stable value. The theorem does not construct the packets, normalized
intertwiners, transfer factors or stable characters. In using connected
restrictions with orbit indices $n,m$, the identification with the local
pair must include the respective factors $n^{-1}$ in the weighted operator
and $m^{-1}$ in the stable distribution. No equality of the indices or
identification of an orthogonal orbit with one special orthogonal
representation is implicit.

## Pure tensors and the conclusion

Partition the places into the distinguished finite place $u$, a finite
set $S$ of retained finite places, the finite archimedean set $A$, and
the remaining places $W$. A `Family.Test` is a source tuple, one target
tuple for every $i$, matching at every place, and a single finite
$T\subset W$ outside which all tuples have their prescribed basic values.
This presents pure restricted products. It allows variations even on $W$
when matching data are given there. The global normalizations used here
are Arthur (4.2.4)–(4.2.5) and Mok (5.2.3)–(5.2.8) with (5.1.12) on
the endoscopic group. In applying the theorem one uses these preceding
formulas to identify the normalized global terms with the tensor operator
trace and the stable tensor evaluation on this presentation. There is no
additional component multiplier.

`Family.Inputs` requires transfer existence at $u$, on $S$ and on $A$,
and local comparison on the allowed archimedean tests for every component.
For each $v\in W$ it requires a fixed source basic function and basic
partners for all components, matching and giving **both** local values
one. Each basic function is the indicator of a compact open subgroup of
volume one. The subgroup and the validity of the fundamental lemma and
unit evaluations in the specified normalizations must be supplied. There
is no assumption of comparison for arbitrary tests on $W$.

For any such family the theorem gives the following conclusions.

1. `Products` computes the operator trace as the product of the $O_{vi}$
   and the stable evaluation as the product of the $E_{vi}$, each over
   $\{u\}\sqcup S\sqcup A\sqcup T$, even before imposing matching.
2. `Compatible` gives invariance under enlargement of $T$ and equality
   of both values for any two presentations with the same source, including
   replacement of matching transfers.
3. `Realizes` takes **any** $f$ at $u$, tuple $p$ on $S$, matching
   $g_i,q_{vi}$ for every $i$, and one tuple $t$ on $A$. It realizes
   precisely these data in a single test with $T=\varnothing$.
4. In `Family.comparison` use these tests as `Z` and
   $a_i(t)=\prod_{v\in A}O_{vi}(t_v)$ as `arch`. The theorem gives
   `RestrictedComparison.Factors` and `.Transfers`. In particular the
   same test gives, simultaneously for every $i$,
   $$
   O_{ui}(f)\prod_{v\in S}O_{vi}(p_v)\,a_i(t),
   \qquad
   E_{ui}(g_i)\prod_{v\in S}E_{vi}(q_{vi})\,a_i(t).
   $$
   The example at the end checks the application to
   `RestrictedComparisonStatement`. For finite $X$ the other hypotheses
   are the sum on this `Z`, linear independence of the functions $a_i$,
   and operator detection at $u$ and each retained place for the chosen
   component.
5. `Removable` fixes $i$ and $B\subseteq S$. Require a test with nonzero
   operator value at each place of $B$ for $i$, and equality of stable
   and operator values on all allowed matching pairs there for $i$. Then
   both expressions with $S$ replaced by $S\setminus B$ and multiplied
   by the same fixed $c_i\ne0$ can be realized for arbitrary remaining
   matching data for $i$ and arbitrary $t$. The tuples on $S$ in this
   conclusion have unused entries on $B$. This permits cancellation in
   an isolated component. It gives no cancellation of varying $c_i$ from
   a sum over $i$.

## Scope of the local inputs

Arthur Lemma 6.4.1 (pp. 332–334) is for a nonarchimedean field in the
setting of §6.4 with $r\le3$ and $N_j=1$ for every constituent. At
(6.4.5), Proposition 6.3.1(ii) gives a sum of quasicharacters. In the
all-self-dual case there are at most three distinct constituents. With
a non-self-dual constituent the argument instead uses descent for the
nonregular Weyl element. The lemma allows ramification and gives no
unit evaluation for such a place. Local comparison (including the
dyadic argument where needed) and nonvanishing on the actual test space
are independent inputs to removal. One can keep these places in $S$
through component separation.

Mok Proposition 7.4.3 (pp. 203–205) gives local comparison for a spherical
bounded parameter over a nonarchimedean field with unramified quadratic
extension, and value one for every component on the standard special
maximal compact indicator with the source normalization. Use compatible
basic transfers as well to put the place in $W$. Treat the split general
linear case separately as on p. 208. The proposition supplies no such
conclusion at a ramified extension. Its special argument on p. 204 uses
a singleton elliptic range in case (1) and a minimal Levi at infinity.
For the general archimedean comparison one needs the appropriate
independent local result, for example Mok Proposition 7.4.5 in relative
general position. The construction does not derive these inputs or use
the final local intertwining relation at $u$.
