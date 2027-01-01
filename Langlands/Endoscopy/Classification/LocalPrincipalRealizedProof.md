# Principal Aubert compatibility from the measured geometry

`LocalSystem.principalRealized` proves
[`PrincipalRealizedStatement`](LocalPrincipalRealized.md). Write $B$ for
`L.table K` and $D$ for `L.transfer K`. Fix a co-tempered key $x$ within
the degree bound of $U$. Suppose a finite virtual character $v$ satisfies

$$
  Y.\mathrm{transport}.\mathrm{inputTrace}(f)
    = B.S.\mathrm{realize}(B.P(x),v,t.\mathrm{val})
$$

for every principal matching pair $(f,t)$ at $x$. The conclusion is that
for every such pair,

$$
  Y.\mathrm{cuts}(f) = U.J.\mathrm{realize}(B.P(x),0,v,t.\mathrm{val}).
$$

This is [`D.PrincipalAubert`](LocalAubertTransfer.md). The argument uses
the two descent calculations of [`principal_of_base`](AubertBaseDescent.md)
with the same measured rows throughout.

## One presentation for both comparisons

Apply [`PrincipalGeometry.spec`](AubertPrincipalGeometry.md) with
`normRows`, `normIncidence`, `factorLine` and `normFamily`. It gives the
matrix involution, the twisted cut charts, a rational presentation of
matching and the chamber conditions over $F$. Surjectivity of `Y.target`
and two applications of `Y.newTwist` transport the involution to the
twisted group at $x$. The ordered charts $Z$ and the relabelling $e$
give second countability of the connected ordinary group.

Form `A = Y.sharedRowsOver F Z e cut rows`. Its ordinary charts come from
the zero ordered label. Its Levi rows are the restrictions over $F$ of the
ambient rows, so `A.data` has exactly the Levi rows used in the chamber
conditions. This choice allows $F$ to differ from the GL matrix field.
`RationalPresentation.spec` gives the presentation of matching at $x$ and
repleteness of the ambient rows.

## Jacquet and induction comparisons

* [Coset descent](LocalPrincipalIncidenceProof.md) follows from
  `principalIncidenceOver` using the involution, second countability,
  repleteness and the chamber conditions. `principalCosets` extends the
  coset identities to matching tests at sufficiently large depths. With
  the presentation of matching, `deepLifts` gives simultaneous lifts and
  the eventual trace identities. `principalJacquet` recovers the normalized
  Jacquet comparison on the original Levi tests.
* Each selected Levi row $R$ comes with an ambient row $S$ and a proof
  that $R$ restricts $S$. [`Row.Restricts.lifts`](LocalPrincipalGeometricInductionProof.md)
  uses `Bifactor.leviBifactor` to identify the lifted weights with those
  of $S$. This proves row descent, so `principalDescent` gives matching
  constant terms. The involution and `A.unimodular` give the trace charts.
  `principalTrace` supplies the ordinary and twisted trace formulas that
  `principalInduction` combines with matching of constant terms and the
  ambient presentation.

## Signed sum

The equality `U.J = B.duality M` and `M.Induction x 0 Z.ambient` give
`A.data.Normalized U.J` by `PrincipalExtension.normalized`.
[`principalReduction`](LocalPrincipalReductionProof.md) now applies both
comparisons at each reflection-stable cut, collects the signed Weyl sums
by ordinary parabolic label and uses this normalization to evaluate the
result on $v$.

The change of key, also supplied by `RationalPresentation.spec`, is used
only in the subsequent packet application. There `AubertFamily.principal_of_aubert`
combines the compatibility just proved with the change of key, `ECR1` at
the original key and the packet presentation `L.presents`.
