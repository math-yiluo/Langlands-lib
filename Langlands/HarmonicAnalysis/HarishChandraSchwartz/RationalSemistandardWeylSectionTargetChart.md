# Compact charts of target values at arbitrary representatives

In Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, VI.4.1(ii), printed pp. 312–313
(`waldspurger-2003-plancherel`), the vectors entering the intertwining terms
at a point of an orbit are read in coordinates attached to one fixed
representative `σ`, where they depend smoothly on the parameter `λ` of the
twist `σ_λ`. The orbit point is represented by an arbitrary inducing object
isomorphic to `σ_λ`. This module computes the compact chart of the target
value of a section at such a representative through the literal twist of the
base.

## Setting

The setting is that of `RationalSemistandardWeylSectionTargetValue`. `T` is a
comparison family (`ComparisonFamily`) with inducing naturality
(`InducingNaturality`) and `v` a smooth orbit section. For a representative
`A` of the orbit, the target value of `v` at `A` is `tFE(A)⁻¹ (T A (v A))`,
a vector of the coefficient fiber of the conjugated inducing object
`DynG A` at the trivial unitary parameter `zg 1`, where `tFE` is
`targetFiberEquiv`. `Az w` is the literal twist of the base representative by
the torus coordinate `w`, `zs` the coordinate change from target to source
coordinates, and `Tz w s` the target twist equivalence `targetTwistEquiv`.

## Statements

- `targetValue_transport`: for an isomorphism `e` of two representatives
  `A₁`, `A₂` and any identification `E` of the twists of `DynG A₁` and
  `DynG A₂` by `zg 1`, the target value at `A₂` is the representative
  transport (`representativeTransport`) along `E` of the target value at
  `A₁`. Proof: the fiber identification is natural for representative
  transports (`targetFiberEquiv_transport`, module
  `RationalSemistandardWeylSectionNaturality`); inducing naturality of `T`
  and the coherence of `v` under `e` identify the two values of `T`.

- `unitaryChart_targetValue`: let `A` be a representative with an
  isomorphism `e` from the literal twist `Az (zs z)` of the target coordinate
  `z`, and `E` an identification of the twists of the conjugated inducing
  objects by `zg 1`, whose twisting character is trivial. Then the compact
  chart (`unitaryChart`) of the target value of `v` at `A` is

  ```text
  chartBaseChange (trivialTwistEquiv ∘ E ∘ Tz (zs z) 1)
    (targetChartEquivAt 1)⁻¹ (targetCompactAt z (transportAt z (T (Az (zs z)) (v (Az (zs z)))))).
  ```

  Proof: by `targetValue_transport` the target value at `A` is the transport
  along `E` of the target value at `Az (zs z)`. That value is the transport
  along `Tz (zs z) 1` of its pull-back to the base, and transports compose
  (`representativeTransport_trans`). The compact chart of a transport onto a
  trivial twist is `chartBaseChange` of the compact chart
  (`unitaryChart_representativeTransport`). Finally the compact chart of the
  pull-back to the base is the inverse of `targetChartEquivAt 1` applied to the
  target compact picture, by `targetChartEquivAt_one_eq_chain`.
