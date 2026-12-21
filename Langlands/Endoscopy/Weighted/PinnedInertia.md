# The inertia test at an embedded finite Galois stage

The ramified case of Waldspurger §5.4, p. 155, involves the action on the barred endoscopic group and a character on the compact torus of an unramified ambient group. This module relates the fields and the inertia groups used in these two constructions for `PinnedLieTarget`.

`LiePinnedModel.SplitStage` records a finite Galois subfield of the separable closure, contained in the fixed field of inertia, and splitting the integral torus over its spectral integers. `exists_stage` is an application of the splitting theorem for a relative torus. The matching field may be any finite Galois extension embedded in the separable closure whose image contains this subfield.

`embedded_inertia` identifies its inertia subgroup with the image of separable inertia by lifting automorphisms and using the residue criterion. Consequently the embedding of the splitting field into the matching field takes values in its inertia fixed field. Invariance of the minimal polynomial under the embedding and the spectral bound on the valuation give a map on integers. Base change of the splitting along this map proves `splits_embedded`. `atStage` then obtains integral coordinates on the pinned torus from `LiePinnedModel.nonempty_integral`.

For an identification of automorphism groups intertwining the barred action and the action on a pinning, `PinnedLieTarget.ramified_iff` tests nontriviality on either inertia group. The proof uses both directions of the lifting criterion and injectivity of the identification.
