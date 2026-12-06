# Twists of the vanishing cycles of a strict chart by complexes from the base

Let `k` be a field and `f : X ⟶ Spec (endRing k)` a chart over the end trait
of `k`, and let `Λ` be a condensed commutative coefficient ring. Write `i`
for the special fibre and `j` for the geometric generic fibre of the strict
chart (`traitNearbyModel (endStrictRingHom k) f`), and `B^nr` for the strict
pullback `strictChartPullback Λ (endStrictRingHom k) f B` of a complex `B` on
`X`. Let `W₀` be a complex on `Spec k`, with pullback `W₀|_X = chartBaseLine f Λ W₀` to
`X` and `W = strictBaseLine f Λ W₀` to the strict chart. The module
`Langlands.Correspondence.Laumon.VanishingCycles` defines the
vanishing-cycles triangle `chartVanishingTriangle`. The module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange` defines the
base-line identifications: `strictBaseLineTensorIso : (B ⊗ W₀|_X)^nr ≅ B^nr ⊗ W`,
the twist of nearby cycles `nearbyBaseLineTwist`, the special-fibre
identification `specialBaseLineTensorIso`, and the tensor product of
`chartVanishingTriangle` with `Li^* W` (`vanishingBaseLineTensorTriangle`).
This file constructs the twist of vanishing cycles and proves that it is
compatible with these triangles. SGA 7 XIII (2.1.2.3)–(2.1.2.4), printed
pp. 99–100, gives the nearby-cycles term and the specialization triangle
whose third vertex is the vanishing-cycles term. The twist itself is an
internal consequence of the cone construction and the projection formula, on
a fixed chart over `k` with a fixed coefficient ring. It supplies the
invertibility and triangle clauses of `IsVanishingBaseLineTwist`, which is
part of the vanishing-cycles input `VanishingBaseLineSystemStatement` of the
reductions `VanishingBaseLineTensorReductionStatement` and
`LocalFourierBaseLineTensorReductionStatement` (module
`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`). The
latter reduction yields the comparison of the local Fourier transforms with
tensoring by an unramified line, `LocalFourierBaseLineTensorStatement`. This
is different from Laumon (1987), (2.5.2), printed p. 165, which compares
the three local Fourier transforms under pullback along an extension
`k → k₁` of the constant field; the Library proves that comparison as
`localFourierConstantBaseChange`, from base change of the kernels and of the
specialization cones, and does not use the twist constructed here.

Results, for the hypothesis
`h : StrictTraitGenericPointsWeaklyEtaleStatement`, weak étaleness of both
generic maps of the strict target trait, which implies weak étaleness of the
chart's `j`:

* `traitNearbyCyclesTwistIso_refl_inv_eq`: for the strict chart and
  dualizable `W`, the inverse of the twist of nearby cycles with
  `e = Iso.refl`, `(nearbyCyclesTwistIso Λ hW (Iso.refl _) K).inv`, is the
  tensorator of `Li^*`, followed by `Li^*` of the projection morphism of the
  derived adjunction `Lj^* ⊣ Rj_*` (`Adjunction.derivedAdjunction` of
  `upperStarLowerStarAdjunction Λ j`) at `(Lj^* K, W)` and of `Rj_*` of the
  tensorator of `Lj^*`.
* `chartConeTensorHom_hom₂_eq`: for dualizable `W`, the second component of
  `chartConeTensorHom` at `(K, W)`, followed by `chartConeTriangleπ₂Iso` at
  `K ⊗ W`, is `chartConeTriangleπ₂Iso` at `K` whiskered with `Li^* W`,
  followed by `(nearbyCyclesTwistIso Λ hW (Iso.refl _) K).inv`.
* `vanishingBaseLineTwist f Λ h W₀ B : Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W`: the
  map `DerivedTensorCone.tensorTwist` (module
  `Langlands.CategoryTheory.DerivedConeTensorTriangle`) for the cone triangles
  of specialization `chartConeTriangle`, their vertex identifications
  `chartConeTriangleπ₁Iso`, `chartConeTriangleπ₂Iso`, the distinguished
  vanishing-cycles triangles (`chartVanishingTriangle_distinguished`), the
  comparison `chartConeTensorHom`, the objects `B^nr` and `W`, and the map
  `strictBaseLineTensorIso.hom`.
* `isIso_vanishingBaseLineTwist_and_exists`: for dualizable `W`,
  `vanishingBaseLineTwist` is an isomorphism. It is also the third component
  of a morphism from the vanishing-cycles triangle of `(B ⊗ W₀|_X)^nr` to
  `vanishingBaseLineTensorTriangle f Λ W₀ B`, whose first component is
  `(specialBaseLineTensorIso f Λ W₀ B).hom` and whose second component is
  `(nearbyBaseLineTwist f Λ W₀ hW B).hom`. These are the first two clauses of
  `IsVanishingBaseLineTwist`.

## Proof

The statements of `LocalFourierBaseChange` are elaborated with the category
structure `ModuleRingedComparison.compactInternalDerivedCategory` on the
derived categories. The generic lemmas, the weil-conjectures constructions
and `chartConeTensorHom` use the derived category's own category structure.
The two are definitionally equal. Elaborator unification of large composites
across them is very slow, so every passage from one to the other is made by
`hkapply` and `kexact` (module `Langlands.Tactic.KernelCongr`). These tactics
build a proof that the two statements are equal by heterogeneous congruence,
and the kernel checks it.

* `traitNearbyCyclesTwistIso_refl_inv_eq` is `nearbyCyclesTwistIso_inv_eq`
  (module `Langlands.Correspondence.Laumon.NearbyCyclesTwistInverse`) for
  the model `traitNearbyModel (endStrictRingHom k) f` and `e = Iso.refl`.
  `Functor.comp_map_comp_map_eq_of_whiskerLeft_refl` removes the whiskered
  identity `Rj_*(Lj^* K ◁ (Iso.refl _).inv)`.
* `chartConeTensorHom_hom₂_eq` combines `chartConeTensorHom_hom₂` (module
  `Langlands.Correspondence.Laumon.ChartConeTensor`) with
  `traitNearbyCyclesTwistIso_refl_inv_eq` through
  `eq_comp_of_eq_comp_of_eq`.
* For `isIso_vanishingBaseLineTwist_and_exists`, apply the generic
  `isIso_tensorTwist_and_comm` with `g = strictBaseLineTensorIso`,
  `m₁ = μIso Li^* (B^nr, W)` and `m₂ = (nearbyCyclesTwistIso Λ hW (Iso.refl _) B^nr).symm`.
  Its hypotheses are `chartConeTensorHom_hom₁` and `chartConeTensorHom_hom₂_eq`.
  The lemma gives that the twist is an isomorphism, and three commutation
  equations for `Li^* g ≫ m₁⁻¹`, `Ψ g ≫ m₂⁻¹` and the twist. These are
  `specialBaseLineTensorIso`, `nearbyBaseLineTwist` and
  `vanishingBaseLineTwist` up to unfolding of definitions. The required
  morphism of triangles is `Triangle.homMk` with these three components, and
  the commutation equations are the lemma's, converted by `kexact`.
