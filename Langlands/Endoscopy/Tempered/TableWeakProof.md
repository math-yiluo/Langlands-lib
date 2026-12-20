# Weak proportionality on supported packet-table tests

`Langlands.Endoscopy.Tempered.tableWeak` proves
`Langlands.Endoscopy.Tempered.TableWeakStatement`. The statement, its notation and its
sources are on the page `TableWeakStatement.md`. As there, $H$ is the open identity
subgroup of the ambient group on the row $x$, $E$ is extension by zero from $H$
(`TablePlace.extend`), $f^{\rm av}$ is the average `outerAverage c f`, $s_0$ is
`p.component z` and $s=s_0+s_\psi$.

The argument combines three results of the Library:

* `tableOperatorDetection` (module `TableOperatorDetectionProof`) removes the average from
  the table operator and gives a test on which the operator is nonzero;
* `leviIsolation` (module `LeviIsolationProof`) gives linear independence of the
  component functions on decomposable archimedean tests;
* `restrictedComparison` (module `RestrictedComparisonProof`) extracts one nonzero scalar
  for a single component from the summed comparison.

The remaining steps are the vanishing of $s_\psi$ on a tempered row and a support argument
for zero extension. No result on stabilization, on the local intertwining relation
`Operators.ALIR`, on the co-tempered case or on the value of the scalar enters the proof.

## Local detection (`TablePlace.detect`)

Let `T : P.Detection` and let $\varphi$ be a test map with `P.OperatorTests A φ`, that is
$A.\mathrm{op}(\varphi f)=R.\mathrm{value}(p,z,E f^{\rm av})$ for every test $f$ on $H$.
Since $H$ is open in a locally compact group, it is locally compact, and the restricted
measure `P.haar` is a Haar measure on $H$ by `BaseChange.isHaarMeasure_comap_subtypeVal`.
Apply `tableOperatorDetection` to this measure, to $\epsilon$, $c$ and the conjugation and
measure-preservation clauses of `T`, and to the resolution `T.S`.

* Its first clause gives $R.\mathrm{value}(p,z,Ef^{\rm av})=R.\mathrm{value}(p,z,Ef)$.
  Hence $A.\mathrm{op}(\varphi f)=R.\mathrm{value}(p,z,Ef)$ for every $f$.
* Its second clause, fed with the subgroup, character, splittings, generic tag, Whittaker
  line, uniqueness, occurrence and surjectivity in `T`, gives a test $f$ with
  $R.\mathrm{value}(p,z,Ef^{\rm av})\neq0$. Then $A.\mathrm{op}(\varphi f)\neq0$.

So `detect` returns a source test with nonzero operator value, together with the identity
$A.\mathrm{op}(\varphi f)=R.\mathrm{value}(p,z,Ef)$ without the average.

## Supported tests come from the identity subgroup (`TablePlace.supported`)

The private lemma `supported` assumes the plus condition only for an even orthogonal row:
if `kind` is `.evenO` then $s_0\in$ `family.plus`. Let $f$ be an ambient test with
`Support` at $s_0$. Put $g=f|_H$ (`SchwartzBruhat.restrictClosed`, using that the open
subgroup $H$ is closed). Then $Eg=f$, checked pointwise:

* at a point of $H$, $Eg$ equals $g$ there, which is $f$ there
  (`SchwartzBruhat.extendZero_apply_of_mem`);
* at a point outside $H$, $Eg$ vanishes (`SchwartzBruhat.extendZero_apply_of_not_mem`).
  The row must then be even orthogonal, because otherwise `B.S.connected` puts every
  point in $H$. Then the plus condition holds, and the first clause of `Support` says
  that $f$ vanishes outside $H$.

## The common scalar (`tableWeakOfDetection`)

`tableWeakOfDetection` takes the conclusion of local detection at the distinguished place
as a hypothesis `hd`, and the nonvanishing at the retained auxiliary places as a
hypothesis `hv`, instead of `Detection` data. It assumes the plus condition only for an
even orthogonal row. So it applies to local geometries where the connected traces are
recovered in a different way, including the full unitary component group. The proof runs
as follows.

1. `Realizes` supplies test maps $\varphi$ and $\psi$ with `OperatorTests`, with
   $A.\mathrm{stable}(\psi h)=(D.E\,x\,s_0).\mathrm{value}(h)$, and with preservation of
   matching. Then `hd` gives a test with nonzero operator value at the distinguished
   place and the identity $A.\mathrm{op}(\varphi g)=R.\mathrm{value}(p,z,Eg)$.
2. `leviIsolation` makes the family `L.value` linearly independent. Suppose
   $\sum_y a_y\,C.\mathrm{arch}_y=0$. For a decomposable test $t$, `RealizesLevi` gives
   an archimedean test $t'$ with $C.\mathrm{arch}_y(t')=L.\mathrm{value}_y(t)$ for every
   component $y$. Evaluating the relation at $t'$ gives
   $\sum_y a_y\,L.\mathrm{value}_y(t)=0$, with the same coefficients. As $t$ is arbitrary,
   all $a_y$ vanish. Hence the archimedean factors `C.arch` are linearly independent.
3. `restrictedComparison`, applied with `Summed`, `Factors`, `Transfers`, this
   independence, the auxiliary nonvanishing and the distinguished nonvanishing, gives
   $e\neq0$ with $A.\mathrm{stable}(g)=e\,A.\mathrm{op}(f)$ for every matching pair
   $(f,g)$ of the original local pair at $x_0$. The helper returns this equality as
   well, for the same $e$.
4. `B.Presents x` and temperedness give `Generic.TemperedBlocks` for the parameter of the
   row, through the second clause of `Presents`. Then `TemperedBlocks.sArthur_eq_zero`
   gives $s_\psi=0$, so $s=s_0$.
5. Let $f$ have `Support` at $s_0$ and let $h$ match $f$ for `D.E x s₀`. By `supported`,
   $f=Eg$ for a test $g$ on $H$. Preservation of matching makes $(\varphi g,\psi h)$ a
   matching pair. Then
   $$
   (D.E\,x\,s_0).\mathrm{value}(h)=A.\mathrm{stable}(\psi h)=e\,A.\mathrm{op}(\varphi g)
   =e\,R.\mathrm{value}(p,z,f).
   $$
   The scalar $e$ does not depend on $f$ or $h$.

## The theorem (`tableWeak`)

For every retained auxiliary place $v$ the hypothesis supplies a table place $Q$, a
`Detection` for $Q$ and a test map with `OperatorTests` for the auxiliary local pair at
$x_0$. `TablePlace.detect` for $Q$ gives a test with nonzero auxiliary operator value. At
the distinguished place, `TablePlace.detect` for the given `Detection` supplies `hd` for
every test map. The plus condition of the statement gives the conditional form used by
the helper. `tableWeakOfDetection` then gives the scalar, and `tableWeak` keeps its part on
the supported packet-table tests, which is `P.Weak`.
