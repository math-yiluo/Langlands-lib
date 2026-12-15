# Two component tests in a finite model

`Langlands.Endoscopy.ECR.Example` specializes the formulas of `Relations`.
This is a finite model of the indexing, character evaluations and matching
predicates. The group tags record dimensions and component indices only.
There is no identification with orbital integrals over a local field.

`catalog` has one block class of dimensions $(1,1)$, one unit, trivial
twisting and admissibility by block count. `ambient` has kind `evenO`,
index two and two copies of this good block, indexed by `Bool`.
Thus $s_\psi=0$, and the determinant of a vector is the sum of its two
coordinates modulo two. It kills the all-ones vector. The two packet
occurrences are labelled by the two characters of a two-point group, with
pairings $1$ and the sign of `evenDet` on the quotient. Writing $f_0,f_1$
for the values at `false` and `true`, the character evaluations are
$f_0+f_1$ and $f_0-f_1$.

`principal` evaluates at the unique twisted point and matches this value
with $f_0$ of the connected test. For ECR2, `transfer` uses a Boolean
embedding, determined by the positive group tag with both characters
trivial. It matches $f_b$ with the sum of the tensor over all four points.
The following table expands the two specializations. Each connected factor
of index one has a single trivial packet member and evaluates by summation
on its two points.

| Datum | $s$ | Positive and negative block counts | Factor indices | Support | Ambient sum |
|---|---|---|---|---|---|
| `innerData` | $0$ | $2,0$ | $2,1$ | $f_1=0$ | $((f_0+f_1)+(f_0-f_1))/2=f_0$ |
| `outerData` | $e_{\rm true}$ | $1,1$ | $1,1$ | $f_0=0$ | $((f_0+f_1)-(f_0-f_1))/2=f_1$ |

For `innerData` the positive factor reuses the ambient packet. Its test
vanishes at `true`, so the product again agrees with the tensor sum.
`innerWitness` and `outerWitness` give explicit full and factor tests with
Lean terms for support and matching. The full test is the point mass at
the indicated component and both factor tests are point masses at `false`.
In particular these matching domains are inhabited. `FiniteRelationsStatement`
specializes ECR1, both ECR2 instances and both independence propositions
for all allowed tests. It does not prove those propositions.

## Origin

The example is obtained by taking two identical one-dimensional summands
and the two characters of the component group in the sums of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§§1.5–1.6 pp. 20–22, especially the support clauses before (ECR2).
The two-point test spaces and finite matching rule are internal choices.
