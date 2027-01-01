# Localization and finite direct image for affine tests

The reductions here concern the compact support version of the affine criterion of Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), §5.2. They use degree zero and keep the bound real.

`closedIntoTower` presents the coordinate algebra of an affine scheme of finite type over an affine base as a quotient of a polynomial algebra. Its generators give a morphism to the corresponding iterated relative affine line. The formula for this morphism on global sections makes that map of rings surjective, hence the morphism is a closed immersion.

`DetectsUpper.of_iso` transports the criterion across an isomorphism. Étale restriction preserves the tests by composition. By `onTestsAffineShriek`, for a finite morphism the base change of an affine étale test is still affine and étale over the source. Compact base change and composition of compact direct images identify its cohomology with that of the test on the direct image. Thus the criterion for the finite direct image implies the criterion for the original complex by reflection of the weight bound along finite maps. An affine open neighborhood of each closed point suffices by `boundOfPieces`.

For a finite scheme whose compact cohomology with the given coefficients is concentrated in degree zero, the identity test gives the only possibly nonzero bound. Finite direct image then reflects this bound to the scheme.
