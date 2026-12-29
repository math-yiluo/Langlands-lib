# A rational Lie base point at a surviving twist

The choice of $X$ in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.3–5.4, pp. 151–153, requires a rational representative of a geometric Lie orbit. `Family.Common.member` supplies one at the surviving twist used for the common comparison. For instance, `N.exists_descent a S.member ha` now takes only a split direction beyond the attached comparison data.

## Regularity and descent

`DiagramFrameOrbit.regular_open` tests a geometric Lie vector by its full stabilizer. The kernel of its adjoint Lie map lies in the tangent space of this stabilizer by the formula for the differential of the adjoint representation. If the stabilizer is a maximal torus, the dimension of that tangent space equals the rank. The opposite bound on stabilizer dimensions from dominance gives membership in the regular open.

`DiagramFrameOrbit.rational` works in characteristic zero for a quasi-split group. It uses `slice_conjugate` and `slice_fixed` from `QuasiSplitRegularLieOrbitProof` with the preceding test for regularity. A Galois-compatible pinning gives a Kostant section over the algebraic closure. The orbit meets the section and the characteristic value determines its intersection point uniquely. Galois stability of the orbit and of the slice therefore makes this point rational. The conjugator is retained in the conclusion.

## Application to the diagram

Write $y$ for the transporter. The defect $(\sigma y)^{-1}y$ is a product $zn$ of a central and a neutral element. In `vector_stable`, the element $yny^{-1}$ takes the Galois transform of the transported vector back to the vector since $z$ acts trivially. Injectivity of the differential of the inclusion gives the equality in the neutral group itself.

`geometric_torus` first applies the full stabilizer calculation at the original rational vector. Conjugation by $y$ induces a geometric isomorphism of neutral groups by smoothness and equality of geometric point images. Differentiation identifies the transported vector, and base change and transport of the element centralizer give the required maximal torus. Thus `orbit_nonempty` applies as soon as the rebased group is quasi-split. For a common comparison the intersected reductive source model gives `Common.quasiSplit` and hence `Common.member`.
