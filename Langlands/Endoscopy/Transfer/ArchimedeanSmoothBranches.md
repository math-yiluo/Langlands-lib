# Smooth families of archimedean matching rows

`Langlands.Endoscopy.Transfer.Archimedean.SmoothBranchesStatement`
is an internal local image criterion. It uses the parameter maps of
`GeometricTransfer.ArchIntegrals.Parameters` and the two statements
`CentralAverageStatement` and `StableInterpolationStatement` as premises.
The idea is to extend interpolation on a single fiber to a neighborhood
by multiplying auxiliary tests by smooth functions of the invariant
parameter.

## Hypotheses at one parameter

Write $p(j)$ for the target parameter of the projection of a strongly
ambient-regular auxiliary row $j$. A condition on rows holds near $t$
if it holds for every row with parameter in some neighborhood of $t$.
In particular this includes every row over $t$ itself.

Choose a finite set $s$ of rows over $t$, a function $\sigma$ from rows
to rows, and a complex weight $a$ on the rows. `SmoothValues` for a
function $y$ means that for each $i\in s$ some smooth complex function
$m_i$ on the real parameter space satisfies

$$
y(j)=a(j)m_i(p(j))
$$

near $t$ on the branch $\sigma(j)=i$. The neighborhood may depend on
$i$ and $y$. The formula requires vanishing where the weight is zero.

`SmoothBranches` imposes the following conditions.

* Near $t$, every row belongs to one of these branches. For $i\in s$
  we have $p(i)=t$, $\sigma(i)=i$ and $a(i)=1$.
* If two rows of $s$ are geometrically conjugate after translation
  by a rational central kernel point $c$, they coincide and
  $\chi(c)=1$. Hence finite stable interpolation allows independent
  values on $s$.
* For the fixed choice of stable representatives, the values of every
  auxiliary test under the stable orbital integrals satisfy `SmoothValues`
  for this same $\sigma$ and $a$.

The third hypothesis is an analytic condition on the target orbital
integrals. No smoothness or nonvanishing of the weight itself is assumed.

## Image and transfer

Assume coherent stable measures. Under these branch hypotheses,
`SmoothValues` is necessary and sufficient for realization of $y$ near
$t$ by a single auxiliary test. Its nonzero locus can be required to
project inside any prescribed open neighborhood of the projections of $s$.
The sufficiency direction uses finite interpolation at the center and
successive corrections on the branches. A correction that vanishes on
the previously treated branches and takes value one at the next center
has a smooth scalar coefficient nonzero near $t$ there. Local division
then allows the next branch to be treated as well.

For transfer, also assume the factor law and compatible measures.
Fix source representatives and a source test $f$. Let $\Omega$ be any
set of parameters at each of which branches as above exist and the raw
transfer sums for $f$ satisfy `SmoothValues` on them. A matching
auxiliary test exists exactly when the nonzero transfer sums have
bounded parameter support in the sense of `Localization.Bounded`
(containment in a compact set) and the matching germ is realizable at
each parameter outside $\Omega$. This follows by applying the local
image criterion on $\Omega$ and the localization theorem. Establishing
the branch hypotheses and treating the remaining germs are separate
analytic questions.
