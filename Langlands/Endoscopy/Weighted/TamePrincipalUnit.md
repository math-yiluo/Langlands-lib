# Principal units in the tame field

Let \(B\) be a tame frame over a field frame with residue field \(k\).
`TameFrame.principalUnits` is the subgroup of units of \(B\)'s tame field
whose images in the separable closure are principal units. In terms of
the multiplicative valuation \(v_s\) of that closure, the condition is
\(v_s(x-1)<1\). For any natural number \(n\) prime to the characteristic
of \(k\), `TameFrame.principalPowEquiv` is the automorphism \(x\mapsto x^n\)
of this subgroup.

The construction descends the principal root lemmas of
`Langlands.Geometry.Building.TorusFiltration.TameGalois` to the field of
the frame. By `FieldFrame.isUnit_natCast`, the exponent is a unit in the
base integer ring, hence also in the integers of the separable closure.
For a principal unit \(x\), `exists_principal_root` gives an \(n\)th root
\(a\) in the closure with \(v_s(a-1)=v_s(x-1)\). Each automorphism fixing
the tame field preserves the valuation and fixes \(x\), so its image of
\(a\) is another principal root. By `eq_of_principal_pow_eq` it fixes \(a\).
The fixed field theorem puts \(a\) in the tame field. The strict valuation
bound rules out zero, giving a unit. `TameFrame.exists_principal_pow`
retains the valuation equality. Uniqueness also gives injectivity of
powering, completing the construction of the automorphism.

For a graded field \(P\), `GradedField.sameGradedTerm_one_iff` identifies
`SameGradedTerm P P x 1` with the strict additive bound \(0<P.val(x-1)\).
Equality of reductions at depth zero gives this bound by the kernel
description. Conversely the bound gives equality of valuations by the
nonarchimedean property. At every depth where both reductions are defined,
the depth is at most zero since the piece contains \(1\). The difference
then belongs to the kernel of reduction at that depth.

`TameGrading.mem_principalUnits_iff` applies the valuation comparison of
the tame grading and the order reversal of the logarithmic valuation to
identify this graded condition with membership in the subgroup.
Consequently `TameGrading.existsUnique_principal_pow` gives a unique
\(n\)th root with graded term one for every tame-field unit with graded
term one, under the same coprimality hypothesis.
