# Compact-finite exceptional residues from three analytic inputs

`kpExceptionalResidueKFiniteFromInputs` proves the implication
`KPExceptionalResidueKFiniteFromInputs`. The three premises are
`KPEisensteinLimitEquivarianceKFiniteStatement`,
`KPExceptionalConstantTermHolomorphyKFiniteStatement` and
`KPEisensteinConstantTermPrincipleKFiniteStatement`. The conclusion is
`KPExceptionalResidueKFiniteStatement`. This module proves the implication only.

This is a variant of the argument of [KPExceptionalResidueFromInputs](KPExceptionalResidueFromInputs.md)
for the limit of Kazhdan and Patterson, *Metaplectic forms*, §II.1, p. 113. Both the
hypotheses on the continued family and the properties required of its residue concern the
same set `S` of sections finite under the archimedean compact subgroup. In particular,
the action on residues (§II.2, p. 118) is expressed here by comparing values whenever both
arguments belong to `S`.

## Passing from holomorphic values to the residue

`residueOnSet` works for any set `S` of sections, including an empty one.
It assumes pointwise meromorphy and two properties of normalized families. First, for each
analytic normalizing factor `C` as in the residue problem and each `f ∈ S`, the product
`C ν * Eis ν f` on `U` extends near zero to a family `H ν` of smooth metaplectic forms,
holomorphic pointwise. Second, whenever multiplication by an analytic scalar gives
pointwise analytic extensions at zero for all sections in `S`, their values at zero
commute with translations on pairs of inputs in `S`.

The lemma `IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor` supplies `C`
from the exceptional character, its exponent and the completed root L-functions. We restrict
pointwise differentiability to an open neighborhood of zero and deduce analyticity there.
Continuity at zero then gives existence by `exists_isKPExceptionalResidue_of_eventually_eq`.

For any residue `θ` and `f ∈ S`, meromorphy at the evaluation point `g = 1` for this `f`
gives density of `U`. By `IsKPExceptionalResidue.eq_of_eventually_eq`, using meromorphy of
the completed factors and the local identity for `C`, each `θ f g` equals `H 0 g`. Thus
`θ f` is a smooth metaplectic form. The same uniqueness argument identifies the analytic
values at zero for all sections, so the second hypothesis applies directly to `θ`.

## Supplying the two properties

`kpExceptionalResidueKFiniteStatement_of_inputs` uses `compactSpace_adeleQuotient` for the
constant-term hypotheses. The exceptional exponent satisfies `n (l i - l j) = j - i` for
`i < j`, by `IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq`. Since `n` is positive,
the exponent is strictly decreasing. Thus zero is in the open positive chamber. Apply limit
equivariance at zero to the flat families through `f` and `R(h) f`, both in `S` by hypothesis.
Their values at zero are the given sections by `flatBorelFamily_zero`, which gives the
relation required of those two families at the parameter of evaluation.

For the extension of `C ν * Eis ν f`, apply the constant-term principle at zero with
numerator `C` and denominator identically one. Its constant-term hypothesis is exactly the
holomorphy supplied by the second input after dividing by one, on a neighborhood that may
depend on `f` and is common to all `g`. The conclusion gives the desired extension and
smooth metaplectic values on a neighborhood of zero.
