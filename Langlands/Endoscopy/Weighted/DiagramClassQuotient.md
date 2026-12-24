# Ordinary rational classes on the covering Lie algebras

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 153–154,
uses the inclusion of the two stable loci in the covering Lie algebras
to define (4). The acting groups are the full rational Levis $R(F)$
and $M(F)$. Using the rational points of the covers at this step would
already separate the orbits needed later in (5).

For a shift datum `D` and a barred locus `U`, `D.rationalClasses U`
is the quotient of the rational points in `I.classOf U` by the pullback
of the adjoint orbit relation along the differential of `D.f`.
It makes sense even for an empty locus. In characteristic zero over
an algebraic closure, `diagramLeviCover` gives an injective differential
and a unique compatible linear action. Restricting that action to
rational points gives `ordinaryAction`. Injectivity proves
`rationalClass_eq_iff`, which identifies equality in the quotient with
conjugacy under this action on the covering Lie algebra.

`DiagramForwardRestrictedShift.classEquiv` constructs (4) from
`T.IdentifiesClasses U Zbar`. The input contains the comparison of
transporters and coverage on centrally translated points. Translation
by a rational central vector preserves and reflects orbit equivalence
because every adjoint operator fixes the vector and addition cancels.
This is `rationalClass_shift_iff`. The comparison of transporters
therefore shows that inclusion preserves and reflects the two ordinary
class relations. `Quotient.map` descends the inclusion, reflection gives
injectivity, and translated coverage gives surjectivity.
`classEquiv_apply` records its value on each representative as the
class of the differential of the covering Levi inclusion.
