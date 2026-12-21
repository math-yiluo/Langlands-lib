# Rational semisimple classes for a multiple group

Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`), §1, pp. 11–13, (1.4) and (1.6),
sums over rational semisimple classes whose images at $S$ coincide with the
specified semisimple part. The multiple group and orbital conventions are
those of *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), §§1–2 and §7, pp. 73–74, as implemented
in `Frame`, `LocalProduct`, `MultipleHom` and `OrbitalClasses`.

`RationalSS C` selects the conjugacy classes in $C(F)$ containing a
semisimple element. `RationalClasses` takes the disjoint union over the
components, retaining the index. Over a number field `localizeClass` applies
the homomorphism `rationalAt` to this conjugacy class on the given component.
It gives a conjugacy class in the product of the local component groups of
points indexed by $S$. The formula `localizeClass_eq_iff` checks equality
with a specified class by conjugacy of a representative. These classes can
be taken directly on the central quotient. The construction by itself does
not impose a central character or ellipticity.

`Component.semisimple_iff` proves that the geometric matrix condition in
`OrbitalClasses` agrees with semisimplicity over the ground field in every
rational representation. For each matrix, `Lie.coordinateTensorEquiv`
intertwines tensor extension of its operator with the matrix operator over
the algebraic closure. Semisimplicity descends by the scalar extension result
in `Langlands.Algebra.AdjointCentralizerBaseChange` and ascends because the
field has characteristic zero. This also gives invariance under rational
conjugation and preservation under group morphisms by `SemisimplePoint`.

`MultipleGroup.SimplyConnectedDerived` requires the condition on every
component. `CentralExtension.componentQuotient` and `componentZExtension`
extract the corresponding morphisms with their scheme-theoretic quotient
properties, the latter under the simply connected derived hypothesis.
`RationalSS.map` uses the induced map of conjugacy classes. Two classes in
the same component have equal images under this map for a central extension
exactly when their representatives are conjugate up to a rational translation
by the kernel. This is `map_eq_iff_translate`, obtained from the rational
point comparison in `CentralTranslation`.
