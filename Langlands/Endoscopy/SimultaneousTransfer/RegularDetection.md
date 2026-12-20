# Detection by source-regular rows

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.4 pp. 34–35 and I.3.3 p. 60
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
define the stable quotient using all strongly regular points upstairs.
Their transfer identity uses the points strongly regular relative to the
source, and they note that one can test on a dense subset. The following
inputs separate density from the analytic assertion needed for uniqueness.

## Statements in local characteristic zero

* `StableLocalStatement` asks that each [stable orbital sum](Stable.md)
  of a test be locally constant on the subspace of strongly regular points
  upstairs. Assume convergence and the rational transport laws in `Coherent`.
  In addition `TorusMeasures` requires measure preservation by each topological
  group isomorphism of the projected neutral centralizers on rational points
  induced by geometric conjugation. This controls the weights when moving in
  a torus and comparing rational orbits in a stable class.
* `StrongDensityStatement` asks for density of the [matching rows](MatchingRows.md)
  among these upstairs points, for a connected reductive source and twist
  of finite geometric outer order.
* `CommonDensityStatement` uses two such sources and [auxiliary Levi
  coordinates](AuxiliaryLevi.md). It asks for density in the upstairs Levi
  regular set of `commonRows`. These are the Levi matching rows that remain
  strongly regular upstairs in the ambient space and whose images are ambient
  matching rows. Both row conditions refer to geometric strong regularity,
  allowing empty sets of rational matches.

## Conditional verification of determination

`Stable.eq_of_dense` represents two quotient classes by tests. Local constancy
makes the two stable sums continuous. Equality on a dense set therefore
extends to the entire regular set, giving equality of classes by the
[orbital quotient criterion](../SimultaneousTransferQuotient.md).
`Factors.determines` applies this with the second class zero and uses
`StrongDensityStatement`. It proves `Matching.Determines` for the concrete
coefficient family without any existence hypothesis for transfers.
