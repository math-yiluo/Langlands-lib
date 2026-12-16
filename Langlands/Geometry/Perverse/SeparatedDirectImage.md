# Direct image over a possibly nonseparated target

Let $X$ be a scheme of finite type over a field $k$, let $f:Y\to X$ be separated of finite type, and let ℓ be a prime distinct from the characteristic of $k$. The structural map of $X$ to the field need not be separated.

`PushStable ℓ f` says that the ambient derived direct image $Rf_*$ preserves bounded constructibility for the coefficients of `Basic`. Given a proof of this property, `push` restricts the ambient functor to `Db` and `pullPush` restricts the derived adjunction along the two full inclusions. The parameter to `push` certifies that its values belong to the subcategory. It supplies no choice of direct image or adjunction.

`Langlands.Geometry.Perverse.SeparatedDirectImageStatement` states the stability property under the hypotheses above, together with two consequences for the restricted functor.

* For immersions, $Rf_*$ preserves each middle lower bound `ge`.
* For open and closed immersions, the adjunction counit $f^*Rf_*\to 1$ is an isomorphism.

The first assertion extends the separated-scheme finiteness result `ProEtale.CondensedRing.boundedConstructible_rightDerivedLowerStar_obj_of_ringChar_ne` of the pinned WeilConjectures library by locality on the target. Over each affine open of $X$ the inverse image is separated over the field, and weakly étale base change compares the direct images. The two additional conclusions come from the support inequality for pullback and the corresponding counit isomorphisms in the ambient categories. They are useful when cutting a scheme into open and closed pieces.
