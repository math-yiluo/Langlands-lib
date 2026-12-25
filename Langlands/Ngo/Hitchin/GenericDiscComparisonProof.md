# Detecting equality and invertibility on completed discs

`cameralPicardDiscsOfGeneric` proves the geometric generic point test
for the diagram used in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§3.8 and 4.8–4.9.

* `GenericDisc.ext` pulls the two morphisms to an algebraically closed
  field containing the base ring. Smoothness gives a reduced locally
  finite type source there. Rational points detect equality into the
  separated target. The base change is quasi-compact and schematically
  dominant, so equality descends by flatness of the source and
  separatedness of the target. `map_eq_of_points` applies this to
  the algebraic closure of the Laurent field and uses the point
  formula for the reconstructed group morphism.
* `isCameralDiscMap_of_generic` uses this equality directly when the
  source chart already gives the isomorphism over the Laurent field.
* For the version on the curve, `FormalDisc.laurent_mem` places the
  generic point of every disc in the regular open. The map is thus
  invertible on its Laurent fibre by functoriality of base change.
  `GenericDisc.whisker_iso` transports this fact to the point functors
  using the canonical scalar comparison on every Laurent algebra.
* In the given frames the discriminant of the arc is nonzero by
  dominance of the disc and the nonempty regular open. The cameral
  normalization calculation in good characteristic supplies freeness
  and generic étaleness. Normalization therefore induces an isomorphism
  on the generic fixed Weil functors. Cancel this isomorphism and the
  target identification from the composite to get invertibility of
  the source comparison. Retain the given tangent calculation and the
  frame equation on the original disc.
