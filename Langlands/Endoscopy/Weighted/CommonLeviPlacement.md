# Extending the torus placement from the Levi

`CommonTwists.Attached.fullCoordinates` transports the pinned cocharacter coordinates of a refined diagram from the original Levi to the ambient group. This is an internal construction for the comparison in `CommonLeviProjection`. The inclusion of the stabilizer torus into the larger torus is unchanged by `ambientPlacement_into`. The differential into the stabilizer uses exactly the same factorization, so the lift relation holds for the original lattice isomorphism.

Given a matching on this ambient placement, `Attached.CoverMap.fullTorus` builds `Refined.FullTorus`. It takes the closed immersion from the twisted Levi model and the lift to the full simply connected cover from `CommonAmbientLift`. The projection of this lift is the composite through the lower group and the Levi by `ambientLift_comp`.

`fullTorus_agrees` applies when a character of the full group has parameter $(\alpha,1)$ for the matching and restricts on the Levi to the given weight under its rational identification. Uniqueness in `TorusAbelianization.hasParameter_iff` identifies the character with the one defined by the matching. Precomposition with the rational Levi inclusion gives `FullTorus.Agrees` and hence the hypothesis of `FullTorus.weight`.
