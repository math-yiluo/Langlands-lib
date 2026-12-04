# The Lie value in a unitary chart

The correction of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
(C.4.1) and Lemma C.4.2, gives the central parameter with second coordinate
$v-\lambda u\sigma(u)$. Its root point belongs to the doubled-root filtration
(`exists_central_mem_filtration`). Dividing by it leaves the ordinary factor, which
lies in the ordinary filtration (`corrected_factor_mem` in
`KPMoyPrasadUnitaryCorrectedFactor`).

`moyPrasadLieValue_eq_of_central` splits the value along the central parameter
(`moyPrasadLieValue_eq_add` in `KPMoyPrasadUnitaryChartLie`). The vector part is the
intrinsic vector of the point (`map_lieOf_vector_eq` in `KPMoyPrasadUnitaryLieVector`),
and the central part is the doubled-root vector of the central factor
(`map_lieOf_central_eq` in `KPMoyPrasadUnitaryLieCenter`).

`moyPrasadLieValue_eq_sum` combines these for a point of the depth-`r` block. It
gives the factorization `v w` into an ordinary factor of depth `r` and a doubled-root
factor of depth `r`. The vector map vanishes on the doubled root group and is
additive on the root group, so `θV v` is the vector part of the value. Hence the value
equals `θV v` plus the doubled-root vector of `w`, for every chart with the stated
weight identities.
