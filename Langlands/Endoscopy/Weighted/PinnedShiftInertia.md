# Inertia on the shifted Levi

This is a consequence of the integral centralizer geometry and the comparison of star actions for the ramification argument in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4(i), p. 155.

For a pinned group over the local field, `DiagramPinned.inertia_star_of_maximal` takes a maximal torus split over the inertia fixed field. Choose a second pinning on this torus. Inertia acts trivially on its based datum. The equivalence given by independence of the star action intertwines the two actions. Its weight map is injective, so inertia acts trivially on the initial based datum as well.

For an `ExponentialPosition`, `modelEmbedding` transports the torus of the integral centralizer model through the Levi and the lower isomorphism. It remains maximal since its composite with the closed embedding of the Levi in the centralizer is maximal. The integral chamber theorem gives the required splitting. Thus `shiftedStar` holds regardless of the chamber of the shifted pinning. `shifted_split` also recovers splitting for that pinning if its chamber is rational.

The map from the central directions of the ambient group of the cover to those of the shifted Levi is injective and equivariant for the star actions. Applying this after extension to the rationals proves `center_inertia`. The barred splitting then gives `barred_iff` under rationality of the first chamber. The barred endoscopic based action is nontrivial on inertia exactly when the first torus fails to split over the inertia fixed field.

`FullTransfer.detects` applies the neutral root criterion to this obstruction. `zero_of_inertia` uses the resulting transformation on each twist presentation and the common cancellation theorem to annihilate the transferred sum. These last two results require neutral root matching in the Lie charts.
