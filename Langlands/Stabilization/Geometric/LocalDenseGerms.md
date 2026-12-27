# Stable orbital germs on a separating set

The proof of Proposition 3.1 in §3 of James Arthur, *A stable trace
formula III. Proof of the main theorems*, pp. 36–39, passes from
the local Shalika formula on strongly regular points to a global
representative and its singular evaluations. This module derives
the local detection and patching steps for an auxiliary group when
the regular formulas hold on a specified set \(J\).

`AuxiliaryHeight.Separates` means that evaluation on \(J\) distinguishes
stable orbital classes. A dense set has this property by local constancy
of the stable orbital integrals. The set of Levi points regular in
the auxiliary ambient group has it by `stableSeparation`. For almost
compact classes apply separation on each slice, using `eval_slice`
to see the values at all other heights vanish.

In `germ_eq`, suppose two classes agree on the points of \(J\) over
a neighbourhood of a parameter \(c\). Cut both classes by the same
clopen neighbourhood of \(c\) inside that neighbourhood. The cuts
agree everywhere on \(J\), so separation makes them equal. The original
difference therefore belongs to the vanishing subspace at \(c\), and
every distribution in its annihilator takes equal values on the classes.

`GermsOn` asks for a stable orbital representative at each parameter
for each test. It prescribes its singular values at that parameter
and its nearby values on \(J\). `germsOn_of_expansion` obtains these
representatives by Shalika interpolation in the setting of
`LocalAuxiliaryEpsilon`. For `germsOn_univ`, compare a representative
at \(c\) with one at each nearby parameter \(a\). Both give the same
values on \(J\) near \(a\). By `germ_eq` they agree on the whole fibre
at \(a\), in particular at each regular evaluation there.

`extend_on` compares the relevant height slice of an almost compact
class with each local representative, again by `germ_eq`. The height
is locally constant on the parameter space. `value_eq` then gives
the singular identity with finite support in the height variable
on the full stable geometric space. Finally, `glue_on` adds a correction
to the representatives, locally using just its slice at the parameter.
Under a compact bound on the nonzero values of the sum, `glueEvaluations`
patches it by clopen cuts. This last step works on any chosen subset
of the rows, for example the rows over a section of the central heights.
