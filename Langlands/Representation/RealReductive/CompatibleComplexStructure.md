# A complex structure on a real reductive Lie algebra

`RealReductiveGroup.CompatibleComplexStructure` packages the identities for
multiplication by \(i\) on a complex Lie algebra regarded as real, when the
dagger is conjugate-linear. The real-linear endomorphism \(J\) satisfies
\(J^2=-1\), \([JX,Y]=J[X,Y]\), and \((JX)^\dagger=-J(X^\dagger)\).
This internal formulation uses `daggerLie` so that the identities make sense
without a complex scalar action on the underlying group model.

Antisymmetry gives the same bracket identity in the second slot. Applying
both identities gives \([JX,JY]=-[X,Y]\).
