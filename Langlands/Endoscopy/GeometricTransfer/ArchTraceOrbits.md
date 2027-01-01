# Stable functionals on finite unions of geometric classes

Mœglin–Waldspurger, vol. 1, I.5.2, p. 121 and I.5.5, p. 130, relate
finite orbit support and factorization through the stable quotient. Here
`TraceClasses` presents the support by finitely many geometric semisimple
classes. The auxiliary distribution space imposes the finite rational orbit
condition after projection to the group downstairs.

`TraceClasses.iUnion` combines a finite family of presentations, possibly
empty. `TraceClasses.orbits` takes the union of the finite rational semisimple
families given by `geometricRepresentatives` and uses
`OrbitRepresentatives.ofSemisimple` to add the unipotent parts.
`TraceClasses.atParameter` gives a singleton presentation of the class belonging
to a realized trace value.

`ArchIntegrals.stableAuxiliary` is the submodule of `auxiliaryOver` consisting
of functionals vanishing on every test whose stable orbital integrals all
vanish. For a presentation `C`, precomposition with stabilization defines
`forgetStable` using `C.orbits`. `TraceClasses.stable_range` identifies its
range with `stableAuxiliary` by the existence and uniqueness of factorization
in `ArchIntegrals.stableOver_iff`. Injectivity then gives
`TraceClasses.stableEquiv` from the supported continuous dual on the stable
quotient. `stableEquiv_apply` gives the formula on functionals and
`stableEquiv_sum` shows that precomposition commutes with assembly over the
distinct realized trace values, by `TargetFibers.forgetStable_sum`.
