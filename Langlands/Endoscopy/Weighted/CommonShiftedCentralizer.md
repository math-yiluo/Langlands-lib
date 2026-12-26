# Geometric coordinates of the point fixed by the covering group

This is the centralizer calculation for the group side of the expansion in `CommonShiftedExpansion`, in the setting of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, (5)–(6).

The rational Levi coordinates are faithful on the rational twisted coset. Expressing the chosen lift of the torsion factor as a translate of the origin and comparing its ambient image shows that its geometric coordinate is exactly the conjugate of the given semisimple base (`geometric_torsion`). Acting by the rational initial exponential then gives `Refined.geometric_initial`.

The corrected twist morphism maps the lower group into the conjugate of the connected fixed group by `corrected_geometric`. Its elements centralize the conjugated base since the fixed group maps into the centralizer before conjugation. Thus `leviMap_central` applies also to the image of the covering group. The shift of `InitialSplit` commutes with this image, so the image continues to centralize the left translate by that shift (`InitialSplit.central`).

`TorusData.Projection` records a homomorphism and a map of twisted spaces respecting both actions, compatible with the map on the derived cover, and placing the initial exponential times the torsion point at the pinned point. In these coordinates `point` is the composite with the geometric realization of the twisted Levi. Equivariance, the initial value, and the centralizer condition follow by applying the projection to the identities above. In particular `Projection.central` uses the covering square and both actions to transport twisted conjugation.
