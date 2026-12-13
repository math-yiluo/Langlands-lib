# A conditional obstruction to the unrestricted metic lift

`Langlands.KazhdanPatterson.KPMeticLocalComponentLiftObstructionStatement`
gives sufficient conditions for the failure of
`KPMeticLocalComponentLiftStatement`. The conclusion is conditional. No
instance satisfying all the hypotheses is asserted here.

## Why the source of the component maps matters

`IsKPMeticRepresentation n σ` describes a normalized product of irreducible
essentially square-integrable blocks whose central characters are trivial
on the `n`-th roots of unity. The product itself can be reducible. Suppose
there is a surjective intertwiner `q` from `σ` onto an irreducible `π`.
Each component map out of `π` gives one out of `σ` by precomposition with
`q`, with exactly the same image. Thus both the nonzero map and the
spanning condition in `IsCuspidalRealizationLocalComponent` persist.
The original `IsKPMeticLocalComponent` can use `σ` even though the lifting
identity in the conclusion concerns an irreducible representative of the
component. Requiring the metic witness itself to be irreducible in
`KPIrreducibleMeticLocalComponentLiftStatement` addresses this distinction.
The obstruction concerns only the original assertion.

## Hypotheses

Fix one set of data as in the original assertion. These include the number
field containing the roots of unity, the positive covering degree `n`,
rank `r = r' + 1 ≥ 2`, twist `c`, central Steinberg kernels and coefficient
maps with the prescribed inverse pairing on defects, finite place `v`,
faithful kernel character, topological identification `ev` of completions
over the number field and local splitting data `D`.

The following local inputs must be established at `v`.

* There are `σ`, `π` and `q` as above, with `σ` metic and `π` irreducible.
* `HasKPPairedPowerFibers` requires admissibility of `π` and a neighbourhood
  of the identity in the linear group. For every regular semisimple `y` in
  it there is a root `x` with `xⁿ = y` and a finite set `S` of **all**
  such roots. For `t ∈ S` and any character value `b` of `π` at `t`,
  the product `Δ(t)b` equals a finite sum of terms `uᵢ(t)`. Each index
  has its own permutation of `S` negating `uᵢ` and preserving the corrected
  star ratio `x*/t*`. The decomposition and permutations may depend on `y`.
  The lift relation will supply the character values used in this test.
* `HasKPGenuineCharacterDensitiesAtOne` requires that each irreducible
  admissible genuine representation with the specified kernel action have
  a character density on some identity neighbourhood in the cover. For
  every Haar measure it must be locally integrable there and represent the
  distribution on tests supported there. It must give the character values
  at all points there lying over regular semisimple elements.

The separate global occurrence hypothesis is a `CuspidalOperatorRealization`
`S` in which `π`, restricted along the matrix map of `ev`, satisfies
`IsCuspidalRealizationLocalComponent` at `v`. Given all these inputs,
the conclusion is the negation of the original universally quantified lift
statement.

## A possible specialization

Consider `n = 2`, `r = 4`, `c = 0` over `ℚ₅` and a unitary character `χ`
with `χ(−1) = −1`. Write `Stⱼχ` for Steinberg twisted by `χ ∘ det`.
The proposed source is a product of the two blocks
`St₂χ |det|^{±1/2}` in a suitable order. The proposed quotient is
`St₃χ × χ`. One would need the block conditions, the linked-segment
surjection in that order, irreducibility and admissibility of the quotient,
and the character density input for the cover. For the pairing one would
need to control square roots near the identity, decompose the weighted
induced character into `(3,1)` terms, and verify that changing the sign
in the one-dimensional factor reverses each corresponding term while
preserving the actual star ratio. Oddness of `χ` motivates the sign change.
It does not settle the covering signs.

Globally, one possible route would use a cuspidal tensor product transfer
from forms of weights four and six at level five over `ℚ`, followed by a
quartic twist. This would require verifying the forms and transfer, the
local component at five including twists, and occurrence in the stated
realization. These proposals supply no verified instance of the obstruction.

## Origin

This is a derived test for the component formulation in `KPGlobalLiftStatement`
and `KPMeticLocalComponentLiftStatement`. For the role of relevance,
irreducibility and meticity see Flicker and Kazhdan, *Metaplectic
correspondence* (1986), §27.3, p. 103. The weights come from Zou, *Local
metaplectic correspondence and applications* (2023), §3.1, (3.2), with
the determinant correction of `KPCharacterLift`. The density hypothesis
uses the local content of the first two character conditions in
`KPCharacterLocalIntegrabilityStatement`, expressed with `IsCharacterDensityOn`.
The pairing criterion and the suggested specialization are internal to this
argument.
