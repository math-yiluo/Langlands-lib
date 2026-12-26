# The radical measure from local Haar measures

For the central height convention and induction in Arthur, *A stable trace formula I*, §1, pp. 13–14 and §2, pp. 30–34, the scale of the unipotent average matters. The construction here gives the radical measure as the actual pushforward of a finite product of the chosen local Haar measures.

`GlobalKGroup.fromPlaces` evaluates a morphism to a component at the completions, followed by passage to the specified localized components. For an affine closed subgroup this gives a closed embedding by the closed immersion theorem on points and the component homeomorphisms. Its range is the coefficient image by naturality and bijectivity of the maps changing the coefficient algebras.

For a unipotent source, each rational character of the ambient group restricts to the trivial character. Evaluating on the local points gives norm one, so the local logarithm vanishes by the one-place norm formula. Multiplying over all places proves `unipotent_height`. With all infinite places present the image therefore belongs to the indexed central height domain. In particular, `radicalMap` uses no hypothesis about the cells of a radical translate.

The radical is affine by its closed immersion in the affine parabolic and locally of finite type by smoothness. Its map into the radical subgroup on the height domain is surjective by the range comparison. It is a closed embedding since its composition with the two closed subtype inclusions is one. The product of the local Haar measures is Haar, and pushing it along this proper surjective homomorphism gives `radicalHaar`. The measurable embedding integral formula gives `integral_radicalHaar` for complex-valued integrands with the usual Bochner integral convention.

`LeviInduction.integrationOfPlaces` combines this product measure with the local Iwasawa choices. The local measures and compact subgroups must still be chosen compatibly with the desired constant term. The identity expressing the constant term and the almost-everywhere assertion about radical translates are separate inputs.
