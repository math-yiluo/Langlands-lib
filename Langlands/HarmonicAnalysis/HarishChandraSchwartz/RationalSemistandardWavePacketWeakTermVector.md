# The compact chart of the compared opposite value

The density-free Weyl coefficient `commonLeviRegularizedWeakIntertwiningTerm`
(module `RationalSemistandardWavePacketWeakIntertwiningTerm`) applies the
opposite operators to the compared opposite value `comparedOppositeValue C n A v`
of a section `v` at a representative `A`: the target value, for the
opposite compact lift `nbar = oppositeLift C n` and the opposite index
`qbar`, of the comparison `C.fiberComparison t qbar nbar`. In Waldspurger, *La
formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
VI.4.1(ii), printed pp. 312–313 (`waldspurger-2003-plancherel`), this vector
is read in coordinates attached to the base representative of the orbit.

`unitaryChart_comparedOppositeValue`: let `A` be a representative with an
isomorphism `e` from the literal twist `Az (zsb z)` of the target coordinate
`z` of the opposite comparison, and `Etw` an identification of the twists of
the conjugated inducing objects (for the point `gb` of `nbar`) by the trivial
unitary parameter `zgb 1`, whose twisting character is trivial. Then the
compact chart at the target parabolic `P₁b` of the compared opposite value is

```text
chartBaseChange (trivialTwistEquiv ∘ Etw ∘ targetTwistEquiv (zsb z) 1)
  (targetChartEquivAt 1)⁻¹ (targetCompactAt z (transportAt z (Tbar (Az (zsb z)) (v (Az (zsb z)))))).
```

Proof: the compared opposite value is by definition the target value of `v`
at `A` for the opposite comparison, and `unitaryChart_targetValue` (module
`RationalSemistandardWeylSectionTargetChart`) applies, with the inducing
naturality `C.fiberComparison_natural`.
