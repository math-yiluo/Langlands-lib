# Étale locality of polarizations

Let `p : U ⟶ B` be étale and surjective. This module shows that being a polarization
(`DualWitness.IsPolarization`) can be checked after base change along `p`. It is the étale
analogue of `DualWitness.isPolarization_of_opens` in `PolarizedFiniteLevel.ZariskiLocality`,
which treats a covering family of opens, and follows the same proof. It is internal
derived content.

- `exists_lift_of_etale_surjective`: every point `s : Spec K ⟶ B` with `K` algebraically
  closed lifts along `p`. The fibre product of `p` and `s` is nonempty (`p` is
  surjective) and locally of finite type over `Spec K`, hence a Jacobson space, so it has
  a closed point (Mathlib's `nonempty_inter_closedPoints`). Mathlib's
  `pointOfClosedPoint` turns a closed point of a scheme locally of finite type over an
  algebraically closed field into a section, and its first projection is the lift.
- `isIsogeny_of_etale_baseChange`: a homomorphism of abelian schemes over `B` is an
  isogeny (finite, flat and surjective) if its base change along `p` is. The scheme map of
  the base-changed homomorphism is the pullback of `hom f` along the étale surjective
  target projection `pullback.fst C.X.hom p`, by the published
  `hom_baseChange_isPullback`. Finiteness, flatness and surjectivity satisfy fpqc descent
  (the published `SchemeFlatPropertyDescent.finite_descendsAlong_fpqc` and
  `FpqcDescent.descendsAlong_flat_surjective_inf_flat_inf_quasicompact`, and Mathlib for
  surjectivity) and are Zariski local on the target, so they descend along surjective,
  flat, locally finitely presented maps (Mathlib). Applied to this Cartesian square, each
  of the three properties of the base-changed map therefore descends to `hom f`.
- `DualWitness.isPolarization_of_etale`: if `W.pullbackMap P p (W.pullback P p) lam` is a
  polarization for the pullback dual witness, then `lam` is a polarization for `W`. The
  isogeny condition follows from the previous item after removing the dual base-change
  isomorphism `W.baseChangeIso`. For the field condition at a geometric point `s`, lift
  `s` to `s'` along `p`; the condition at `s'` for the pulled-back map is identified with
  the condition at `s' ≫ p = s` for `lam` by `DualWitness.parameterMap_pullbackMap`,
  `dualBaseChangeMap_comp` and `hasFieldAmpleMumfordPresentation_iso` along
  `AbelianScheme.baseChangeCompIso`, exactly as in the Zariski case.
