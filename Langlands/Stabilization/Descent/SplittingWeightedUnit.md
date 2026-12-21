# Weighted evaluation at the unit over a finite set of places

`SplittingWeightedUnitStatement` isolates the passage from the regular local
weighted comparison to the two propositions of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.2.1–2.2,
pp. 774–779. It is a conditional result. It uses parallel Levi expansions
locally, and the ordinary and endoscopic splitting formulas on pure tensors.

## Local inputs

In the intended application the finite set $U$ is disjoint from
$V_{\rm ram}$ for the ambient triplet. The predicate `good v` means the
endoscopic datum itself is unramified at $v$. The spaces `D v` and `A v`
model stable geometric distributions for the datum and ordinary distributions
on the Levi respectively, with distribution transfer `T v`. The finite family
`L v` indexes the local Levis in the splitting formula. For each such Levi,
write $r$ for ordinary weighted evaluation composed with transfer and $e$
for endoscopic weighted evaluation.

* `UnramifiedUnitExpansion r e` writes both forms as sums with common real
  coefficients and common distribution arguments. This abstracts the descent
  to an elliptic datum in VII.2.1 (2) and the parallel ordinary descent
  of II.4.1 (1). One summand with coefficient one suffices in the elliptic
  case. Each pair of terms is `RegularData.transferred` and
  `RegularData.endoscopic` applied to geometric distributions. The inputs
  `RegularData.OnRegular`, `ClassData.LocalExpansions` and `ClassShifts`
  supply the regular comparison and the hypotheses for its extension to
  these distributions.
* `RamifiedUnitExpansion r` writes the ordinary side as a finite weighted
  sum of `RamifiedUnitTerm`s. For each term, transfer is dual to a map on
  test quotients. Its image satisfies $\chi(g)\pi(g)y=y$ for a nontrivial
  character, and ordinary weighted evaluation `R.r` is invariant on these
  translates. These are the consequences of the compact action used on
  p. 777. The group is abstract here. Nontriviality and invariance are
  hypotheses, so this formulation does not require a topology on that group.

The local conclusions are $r=e$ at every unramified place and $r=0$ at every
ramified place, for every Levi index.

## Splitting

The global forms `R` and `E` are on algebraic tensor products over $U$.
The subscript on the distribution in the proposition on p. 779 is printed
as $V$. We use $U$ as in the definition and pure tensor identity immediately
above it. The hypothesis on `R` is the ordinary splitting cited there from
VI.1.13. When the datum is unramified throughout $U$, `E` has the same
expansion with the endoscopic factors. The real scalar `weight j` represents
$d^{\tilde G}_{\tilde M_U}(\tilde M,\tilde L_U)$ for a tuple $j$ of local
Levis. Only agreement of the two sets of coefficients is needed.

The conclusion identifies `R` after tensor transfer with `E` if the datum
is unramified throughout $U$. Otherwise `R` after transfer vanishes, and no
identity is required of `E`. The construction of the splitting formulas,
the transfer laws, and the local expansions from the geometric data lies
outside this statement.
