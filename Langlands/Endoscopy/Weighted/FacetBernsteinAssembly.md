# From the alcove formulas to the Bernstein realization

`bernsteinRealizationReduction` proves `BernsteinRealizationReductionStatement`.
It uses `iwahoriWeylLift` from `FacetIwahoriLiftProof` for the normalizer
lifts and `subsystemBounds` from `FacetSubsystemBoundsProof` for the
restriction to the minimal Levi. Its three hypotheses are Bruhat
decomposition, the complex Hecke corner and the alcove step.

`bernsteinRealization_of_formulas` proves the implication from the Iwahori–Weyl lift, Bruhat, Hecke corner, subsystem bounds and alcove step statements to `BernsteinRealizationStatement`. The construction concerns a single field throughout. The principal series and finite Weyl expansion are those of Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales pondérées* (2009), §§4.3–4.4, pp. 1777–1779, with the unnormalized induction and projection conventions in `FacetHeckeRealization`.

The proof transfers the corner to level actions over the reals and over the height group algebra. The real action and Bruhat uniqueness give the product rules. The pointwise alcove fixer lies in the special compact by closure of the alcove at the base point. Consequently the label of a compact element fixes the base point. Conversely every lift of a spherical motion lies in the compact. Choose the identity as lift of the identity motion.

The adapted cocharacter supplies the parabolic and both contraction criteria. Covering by cells with inverse spherical representatives gives the covering required to form a local parabolic with its own Levi. Uniqueness for the zero translation gives the intersection of the parabolic with the compact inside the alcove fixer. For every dominant translation it gives the distinguished coset needed for the eigenvalue calculation.

Applying the alcove step to the inverse motion and using invariance of length under inversion gives right descent. The span calculation uses this descent and the same positive direction. The level action over the height algebra now yields the desired map by taking the orbit of the identity cell vector. The image and kernel, integral identity, spherical sum, evaluation, coordinates and unit properties follow together from `Transport.bernstein_orbit`.
