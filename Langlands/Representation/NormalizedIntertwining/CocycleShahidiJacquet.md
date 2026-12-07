# Analytic two-block Jacquet functionals on the balanced line

The module `CocycleShahidiJacquet` proves `balancedShahidiJacquetAnalytic`, the
proposition `BalancedShahidiJacquetAnalyticStatement` of
`ShahidiBalancedJacquetStatement`.

## Setting

Let `A` be a smooth representation of `GL_{m+1}(F)` and `B` one of
`GL_{n+1}(F)`, both of Whittaker type for the standard character of the
additive character `ψ`. Let `ℓ₀` and `ℓ₁` be nonzero Whittaker functionals
and `μ` an additive Haar measure on the `(n+1) × (m+1)` matrices. For
`z ∈ ℂ` the pair `A |det|^{z/2}`, `B |det|^{-z/2}` induces Shahidi's
representation `I(z)` (`shahidiSource`). The module writes the two twists
with `Langlands.twist` on the carriers of `A` and `B`. This is the form that
`shahidiTwistedPair` uses, so the two-block induced representation of
`Whittaker.TwoBlockOpenCell` is definitionally `I(z)`.

## Proof

1. **A compact test** (`exists_normalizedShahidiCellCutoff`). The test on the
   rectangular coordinates is the indicator of the integral matrices on which
   the Jacquet character is trivial, divided by the Haar measure of that set.
   The set is compact, open and contains zero. Its cell representatives lie in
   the maximal compact subgroup because the block Weyl representative and the
   unipotent matrices with integral entries are integral with integral
   inverses. Multiplying the test by the Jacquet kernel leaves the normalized
   indicator, so its integral is one.

2. **A section of value one at every parameter** (`exists_balancedShahidiJacquet`).
   At each `z` the Jacquet integral over the open cell, on sections supported
   in the cell with compactly supported restriction, extends to a Whittaker
   functional `J(z)` on `I(z)` by `twoBlockJacquetFunctionalExtension` applied
   to the twisted functionals `ℓ₀` and `ℓ₁`. The module identifies `I(z)` with
   the block-factor induction at the parameter `balancedTwoBlockParameter z`
   (`balancedShahidiSourceEquiv`). The map `extendParameterEquiv` transports a
   section between parameters and keeps its restriction to the maximal compact
   subgroup. `twoBlockCellSection` gives a section at `z = 0` whose restriction
   to the cell is the test times `v₀ ⊗ v₁`, where `ℓ₀(v₀) = ℓ₁(v₁) = 1`. Its
   transport to `z` differs from it by the Iwasawa twist factor. That factor
   is one on the support of the test, because the cell representatives there
   lie in the maximal compact subgroup. The transported section therefore
   stays in the cell submodule with the same restriction, and `J(z)` takes the
   value one on it.

3. **Whittaker type of `I(z)`** (`shahidiCellInduced_whittakerType`). This
   follows from `normalizedProductWhittakerType` and
   `isOfWhittakerType_twist_iff`, since the twisting characters are trivial
   on the upper unipotent subgroup.

4. **Analytic dependence** (`exists_analyticBalancedShahidiJacquet`). By
   step 3 the Whittaker functionals on `I(z)` form a one-dimensional space.
   `functionalKernel_le_relations` then shows that the kernel of the nonzero
   functional `J(z)` lies in the span of the character relations. The
   balanced parameter is a continuous linear function of `z`, hence analytic.
   `analyticAt_flatWhittaker` uses the exhaustion of the upper unipotent group
   by the compact open subgroups `unipotentExhaustion`. Applied with the
   section of step 2, it shows that `z ↦ J(z)(f_z)` is entire whenever `f_z`
   is the transport of one fixed section at parameter `0`.

5. **Flat families** (`exists_balancedShahidiCellSection_of_flat`). A family
   satisfying `IsFlatShahidiSourceFamily` has the same values on the maximal
   compact subgroup at every parameter. It is therefore the transport of its
   value at `0`. The comparison uses `balancedShahidiSourceEval_flat`, the fact
   that the Iwasawa twist is one on the maximal compact subgroup, and the
   injectivity of compact restriction. Conversely, every transported family is
   flat (`balancedShahidiCellSection_isFlat`).

6. **The statement.** `balancedShahidiJacquetAnalytic_core` assembles steps
   2–5 in the form of the statement: the family `J`, its agreement with the
   cell integrals, entire values on flat families, and the flat family of
   value one from step 2. `balancedShahidiJacquetAnalytic` introduces the
   quantifiers of the statement and applies it.
