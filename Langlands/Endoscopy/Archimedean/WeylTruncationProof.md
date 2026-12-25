# Realizing spectral projections on tests

`Langlands.Endoscopy.Archimedean.PW.weylTruncation` proves `WeylTruncationStatement`. The projection comes from Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4, p. 463 (`moeglin-waldspurger-2016-twisted-stabilization-1`), with the invariant families of IV.1.4, p. 433.

`Levi.values_injective` recovers a product family by its scalar evaluations, using injectivity of `PW.Data.read` at each Levi. The two evaluation lemmas for `Levi.project` follow by evaluating `PW.Data.read_project_of_mem` and `PW.Data.read_project_of_notMem` at the given parameter.

To commute a projection with a Weyl operator, fix an output coordinate. If its spectral type is retained, each entry of the finite Weyl row is retained as well, so projecting the input leaves every summand unchanged. If the type is discarded, the projected input contributes zero to every summand. This proves commutation by injectivity of `values`. The same two cases give idempotence.

Commutation shows that the image of any invariant family remains invariant. Restricting the continuous linear projection to the invariant submodule therefore gives the required continuous operator there. When the transform has exactly this submodule as its range, the projected transform has a preimage. The two evaluation lemmas applied to that preimage give agreement on the specified finite set of types and vanishing elsewhere.
