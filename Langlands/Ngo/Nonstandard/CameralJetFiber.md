# Prescribed cameral jets over large finite extensions

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.7.2, 8.6.6 and 8.8.7, motivates the following application of jet interpolation to the choice of global parameters. It separates the size of the twisting line bundle from the size of a finite extension of the ground field.

## Coordinates and interpolation

`CameralJetCoordinates X C n N` uses `n` formal discs with distinct geometric centres on `X` and trivializations of `C` on them. It requires a finite dimensional space `V` over `k`, a bijection between its geometric vectors and the geometric sections of `C`, and a `k`-linear restriction map `ev`. In the geometric coordinate basis this map must give the coefficients of `jetTuple` in orders below `N` on every disc. The existence of these coordinates is a hypothesis, including compatibility with the prescribed trivializations. The bijection by itself makes no assertion about descent of sections.

`CameralChartData.jetThreshold` fixes the smooth proper geometrically connected curve, cameral data, `n` and `N`. For any twist of sufficiently large degree and any such coordinates on the twisted base, the restriction map is surjective. Indeed `toralTwistJetInterpolation` interpolates arbitrary geometric tuples. Using the bijection and compatibility gives surjectivity of the scalar extension of `ev`, which `onto` descends by faithful flatness.

## A prescribed fibre

Given surjectivity and a tuple `w₀` over `k`, `fiber` is the linear jet fibre with value `w₀`. The basis calculation `prescribed_iff` identifies its geometric equation with the prescribed jet equality. For a vector in the fibre over a field `L` and any embedding of `L` in the algebraic closure over `k`, `sectionOver` takes its image to a geometric section. The restriction map commutes with this change of scalar by tensor induction, proving `jet_sectionOver`.

Let `O` be an open in the affine space of vectors. `HasSection` asks for one geometric section with the given jets whose corresponding vector lies in `O`. By `meets` this witnesses the open condition for `LinearJetFiber.vectors_large`. Over finite `k`, `sections_large` therefore gives a vector over every sufficiently large finite extension in `O`, with the prescribed jets on its geometric section for **every** embedding. Producing an allowed geometric section and identifying the vectors with sections over the finite extensions remain separate geometric requirements.
