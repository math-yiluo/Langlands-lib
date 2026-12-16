# Simultaneous radial finiteness of standard constant terms

`standardRadialFamily` presents the chosen standard radical as the range of the geometric unipotent radical. This identifies its normalized quotient integral with the subgroup constant term. The rational compatibility of the lift and the assumed left invariance give the rational invariance required by `coverConstantTermDifferentiation`.

The proof uses `coverLeviCenterAnnihilation` once for the given cofinite ambient ideal. For every parameter and every right translate of the constant term, left invariance by the full radical follows from `coverConstantTermContinuity`. The ambient ideal still kills that translate because central differentiation commutes with right translation and differentiation commutes with the radical integral. The same cofinite Levi ideal therefore annihilates every member's Levi centre orbit. Applying `positiveLeviFamily` gives the asserted finite-dimensional span.
