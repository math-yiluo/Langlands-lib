# Bounded induction for the p-adic local relations

This is a conditional deduction from [the tempered and co-tempered
comparisons](PadicCoRows.md), [the mixed and late steps](PadicStages.md)
and the ordinary induction trace formula. It follows the order of the
local argument in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§1.10, especially Hypothesis 1.10.4 and Remark 1.10.6. The earlier global
input is the discrete realization and comparison in [LateStages](LateStages.md).
The final spectral predicate is a parameter of the induction. Neither
global comparison is established by this argument.

## Induction data

Fix a $p$-adic field, a local system $L$, external comparisons $C$ and a
bound $N$ on standard degree. The local induction uses the row system of
$L$ with `lateComparisons C`, which replaces only the late predicate by
`LateInput`. All packet and operator assignments are fixed throughout.

* `PadicRowsThrough` assumes `DegreeRows` through degree $N$. These
  include the restricted comparisons, tempered alternatives, mixed data
  and parabolic inputs under the hypotheses specified in `DegreeRows`.
  For each index in range it also asks for `PadicCoRows` given full
  conclusions at smaller indices and Hypotheses 1.10.4 and 5.1.1 in
  the [component formulation](ComponentSystem.md). This makes the
  same-degree tempered range explicit.
* `PadicPrior` concerns only degrees **strictly below** $N$. Given the
  strictly smaller conclusions, the current restricted comparison and
  the current relations for all parameters, it supplies the earlier
  global input and the implication from unitarity to the final spectral
  comparison. The earlier input applies only to `GlobalCase`.

## What is obtained at the bound

`PadicCoPrinciples.localStep` first assumes `Below` at one index in range.
The early part of `PadicStagesStatement` supplies both induction hypotheses.
`PadicCoPrinciples.co` now yields the co-tempered stage and distributional
relations. The mixed step gives all the local relations and positivity
off `GlobalCase`. The endpoint condition allows conversion to the indices
of the subgroups of points. The generator induction and the row alternatives
supply the extra tempered assertions.

The resulting `PadicAt` records the restricted comparison, the packet
input and the co-tempered conclusions with subgroup indices, the two
separation conditions, the relations for all parameters in both
normalizations, and unitarity outside `GlobalCase`. For tempered parameters
it records the component subset, pairing bijection, determinant action for
even orthogonal keys and the full-center criterion whenever there is a
positive-length presentation. Pairing bijectivity is supplied in the
co-tempered data. Finally `finish` takes the earlier fibre as input to
obtain the late comparison and unitarity of every occurrence. The final
spectral comparison then completes `Claims.Conclusion`.

`PadicCoPrinciples.through` proves `Below` by well-founded induction on
standard degree. For each index strictly below $N$ apply `localStep`, then
use the two implications in `PadicPrior` with `finish` to obtain the full
conclusion there. This gives `Below` at every index in range and hence
`PadicAt` at each such index. At degree $N$ there is no use of a current
earlier fibre or final spectral comparison to obtain the local relations.
The argument applies also at $N=0$, where `PadicPrior` has empty range.
