# Dévissage of specialization from the unit

`isIso_chartSpecialization_of_triangEnvelope_isDualizable` takes a strict chart whose
rational ℓ-adic specialization unit is invertible, a map from the chart to a separated
finite-type scheme over a field of positive characteristic different from the prime ℓ, and
a bounded constructible complex on that scheme. It proves invertible specialization of the
pullback when the complex lies in the triangulated envelope of the dualizable bounded
constructible complexes. For a proper constant family, this dévissage supplies the local
acyclicity on the open used in the finite-support argument of SGA 4½, *Th. finitude*,
Lemme 2.15.

On the chart, specialization is the restriction to the special fibre of the unit of
`Lj^* ⊣ Rj_*`, where `j` is the geometric generic fibre inclusion. For a dualizable
complex, the projection formula expresses the adjunction unit in terms of its value on
the tensor unit. Both the inclusion of bounded constructible complexes into the derived
category and the derived pullback from the source scheme are strong monoidal, so they
preserve dualizability. The unit restricted to the special fibre is a natural
transformation between triangulated functors compatible with shifts.
`NatTrans.isIso_app_of_triangEnvelope` extends its invertibility from these generators to
their triangulated envelope.
