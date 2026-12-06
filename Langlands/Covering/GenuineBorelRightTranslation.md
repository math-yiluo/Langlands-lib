# Right translations on a covered Borel induction

`IsArchimedeanSmooth.rightTranslation` and `HasFiniteLevel.rightTranslation` preserve the two
right regularity conditions used by `rightTranslation_mem_borelInducedFunctions`. For a right
translate by \(h\), a smooth slice at \(e h\) becomes a smooth slice at \(e\) after composition
with conjugation by the inverse of the infinite component of \(p(h)\). Conjugation on the cover
fixes the identity and gives the corresponding neighbourhood for the finite-level condition.
The left covariance of Borel induction is preserved by associativity.
`borelInducedRightTranslation` restricts the right action on all scalar-valued functions to
this invariant submodule.

Associativity also lets a right translation pass through each block average.
`borelConstantTerm_rightTranslation` applies this to the fold defining `borelConstantTerm`.
The same fold preserves the zero function, as recorded by `borelConstantTerm_zero`.

These are consequences of the Library definitions `IsArchimedeanSmooth`, `HasFiniteLevel`,
`borelInducedFunctions` and `borelConstantTerm`. They apply to the right translations and
Borel induction of Kazhdan and Patterson, *Metaplectic forms* (1984), §II.1, pp. 108–110,
source `kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
