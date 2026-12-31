# Real simultaneous transfer and decomposition at a semisimple fiber

This module combines the real inversion and descent arguments of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.11(ii) and I.5.7–9. The theorem `KDiagram.Fibers.decomposition_of_descent` is conditional on the geometric and analytic inputs below. The same continuous maps $L_e$ on the K-space invariant quotient occur throughout.

## Conclusions

`MeasuredImage` gives injectivity on tests with Haar lines. An elliptic tuple lies in the image precisely when it has a unique simultaneous extension to the additional Levi coordinates. The cuspidal image is the product of the automorphism-fixed stable cuspidal spaces with their Haar lines.

For a fixed source support $O$ in `Z.Fibers s O` and the prescribed stable target fibers, `Decomposition` gives surjectivity of geometric transfer and describes its kernel as `inducedRelations`. The latter is the sum of the following spaces in the product over the finite set of elliptic data.

* The images of induction from irrelevant restrictions.
* For each occurrence of a relevant datum, the image of induction on distributions of automorphism average zero.
* For any two occurrences of one such datum, the image of the difference of the two inductions on fixed distributions.

The inductions here are transposes of the supplied restrictions on localized tests. `inducedRelations_eq` applies `JetRestrictions.inductionRelations_eq` to identify this sum with the images of the transposed equations. Every source distribution is a sum of individual elliptic transfers. For every elliptic family $a$ and measured source test $x$ the resulting pairing is

$$\langle \operatorname{transfer}_{\mathrm{geom}}(a),x\rangle
 = \sum_e \langle a_e, (\operatorname{transfer}(x))_e\rangle.$$

## Inputs and proof

The chart rays and the detection of vanishing are both relative to `KOrbital.locus O`. The same proof applies to the geometric semisimple class and to a specified (st1) class when the hypotheses hold over that support.

The hypotheses include a K-space diagram with compatible fiber restrictions and localization of the maps $L_e$, and a matching formula for each $L_e$ on regular rows. The proof uses this formula twice.

1. Presentations by rational representatives identify the elliptic rows with the given finite matrices. `image_of_descent` uses elliptic descent and the comparison of filtrations, with covering, source grading, the target leading term, detection and lifting on the proper layers. This gives the two measured images and also the projected image in Haar coordinates. The latter, together with `JetFiltration`, gives the kernel by `transferGeom_kernel` and `inducedRelations_eq`.
2. The source chamber charts are required to lie over the chosen support along their regular directions. Vanishing of all homogeneous terms must imply zero localization. Each open patch has `RayData` along each of its directions, including separating permutations and bounded inverse factors. `directionsOfChambers` uses the finite inverse formula on these rays and the polynomial identity principle of `ArchChamber` to obtain separating directions. This gives injectivity on localized tests and hence surjectivity of their measured transpose. `exists_sum` and `transferGeom_pairing` supply the individual expansion and pairing.

Existence of the test maps, diagrams, chambers, rational representatives and the descent and filtration data remains an input to this result.
