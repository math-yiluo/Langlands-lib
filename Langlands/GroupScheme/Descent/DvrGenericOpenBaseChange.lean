import Langlands.AlgebraicGeometry.SmoothDvrFibreGenericPoints
import Langlands.AlgebraicGeometry.DvrSmoothening.Reduction
import Langlands.AlgebraicGeometry.SeparableReducedBaseChange
import Langlands.AlgebraicGeometry.SmoothDvrAffineOpenGeometry

/-! # Base change of the open generic fibre of a discrete valuation ring -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.Descent

private def dvrSpectrumEquivBool (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : (Spec (CommRingCat.of R) : Type u) ≃ Bool := by
  classical
  let g : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  let c := IsLocalRing.closedPoint R
  have hcg : c ≠ g := fun h ↦ IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal h)
  refine Equiv.ofBijective (fun x ↦ decide (x = c)) ⟨?_, ?_⟩
  · intro x y h
    by_cases hx : x = c
    · have hy : y = c := of_decide_eq_true (h.symm.trans (decide_eq_true hx))
      exact hx.trans hy.symm
    · have hy : y ≠ c := of_decide_eq_false (h.symm.trans (decide_eq_false hx))
      exact ((SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R x).resolve_right hx).trans
        ((SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R y).resolve_right hy).symm
  · intro b
    cases b
    · exact ⟨g, decide_eq_false hcg.symm⟩
    · exact ⟨c, decide_eq_true rfl⟩

/-- A surjective map between spectra of domain DVRs is injective on points. -/
theorem injective_of_surjective_dvrSpec {R R' : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    (p : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)) [Surjective p] :
    Function.Injective p := by
  have : Finite (Spec (CommRingCat.of R')) := SmoothDvrFibreGenericPoints.finite_base R'
  exact p.surjective.injective_of_finite ((dvrSpectrumEquivBool R').trans (dvrSpectrumEquivBool R).symm)

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The canonical morphism from the fraction-field spectrum is an open immersion. -/
theorem dvrFractionSpec_isOpenImmersion :
    IsOpenImmersion (Spec.algebraMap R (FractionRing R)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := DvrSmoothening.isLocalization_away_of_irreducible (FractionRing R) hπ
  exact IsOpenImmersion.of_isLocalization π

omit [IsDiscreteValuationRing R] in
/-- The image of the fraction-field spectrum consists of the generic point. -/
theorem dvrFractionSpec_mem_range_iff (x : Spec (CommRingCat.of R)) :
    x ∈ Set.range (Spec.algebraMap R (FractionRing R)) ↔ x = (⊥ : PrimeSpectrum R) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact PrimeSpectrum.ext (DvrSmoothening.specMap_algebraMap_fraction_apply (FractionRing R) y)
  · rintro rfl
    exact ⟨IsLocalRing.closedPoint (FractionRing R),
      PrimeSpectrum.ext (DvrSmoothening.specMap_algebraMap_fraction_apply (FractionRing R) _)⟩

variable (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
  [Module.FaithfullyFlat R R']

local notation "K" => FractionRing R
local notation "K'" => FractionRing R'
local instance : Algebra K K' := FractionRing.liftAlgebra R K'
local instance : IsScalarTower R K K' := FractionRing.isScalarTower_liftAlgebra R K'

omit [IsDiscreteValuationRing R] [IsDiscreteValuationRing R'] in
private theorem dvrSpec_maps_generic :
    Spec.algebraMap R R' (⊥ : PrimeSpectrum R') = (⊥ : PrimeSpectrum R) :=
  PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R R'))

private theorem dvrSpec_closed_ne_generic (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] :
    IsLocalRing.closedPoint A ≠ (⊥ : PrimeSpectrum A) :=
  fun h ↦ IsDiscreteValuationRing.not_a_field A (congrArg PrimeSpectrum.asIdeal h)

/-- The fraction-field spectra form a cartesian square over a faithfully flat extension of DVRs. -/
theorem dvrFractionSpec_isPullback :
    IsPullback (Spec.algebraMap K K') (Spec.algebraMap R' K')
      (Spec.algebraMap R K) (Spec.algebraMap R R') := by
  have := dvrFractionSpec_isOpenImmersion R
  have := dvrFractionSpec_isOpenImmersion R'
  have : Surjective (Spec.algebraMap R R') :=
    ((flat_and_surjective_SpecMap_iff _).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2
  apply IsOpenImmersion.isPullback
  · change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact (IsScalarTower.algebraMap_apply R R' K' r).symm.trans
      (IsScalarTower.algebraMap_apply R K K' r)
  · ext x
    change Spec.algebraMap R R' x ∈ Set.range (Spec.algebraMap R K) ↔
      x ∈ Set.range (Spec.algebraMap R' K')
    rw [dvrFractionSpec_mem_range_iff, dvrFractionSpec_mem_range_iff]
    have hclosed : Spec.algebraMap R R' (IsLocalRing.closedPoint R') =
        IsLocalRing.closedPoint R := by
      obtain ⟨y, hy⟩ := (Spec.algebraMap R R').surjective (IsLocalRing.closedPoint R)
      rcases SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R' y with h | h
      · have h0 : y = (⊥ : PrimeSpectrum R') := h
        rw [h0, dvrSpec_maps_generic R R'] at hy
        exact (dvrSpec_closed_ne_generic R hy.symm).elim
      · simpa only [h] using hy
    rcases SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R' x with hx | hx
    · have hx0 : x = (⊥ : PrimeSpectrum R') := hx
      simp only [hx0, dvrSpec_maps_generic R R']
    · rw [hx, hclosed]
      exact iff_of_false (dvrSpec_closed_ne_generic R) (dvrSpec_closed_ne_generic R')

/-- Base change along a generically separable extension of DVRs preserves reducedness
for locally Noetherian schemes over the open generic point. -/
theorem isReduced_pullback_of_separable_dvrFraction [Algebra.IsSeparable K K']
    {X Y : Scheme.{u}} [IsReduced X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (CommRingCat.of K)) (a : Y ⟶ X) (b : Y ⟶ Spec (CommRingCat.of R'))
    (h : IsPullback a b (f ≫ Spec.algebraMap R K) (Spec.algebraMap R R')) :
    IsReduced Y := by
  have hK := dvrFractionSpec_isPullback R R'
  let c := hK.lift (a ≫ f) b (by simpa only [Category.assoc] using h.w)
  have hcb : c ≫ Spec.algebraMap R' K' = b := hK.lift_snd _ _ _
  have hca : c ≫ Spec.algebraMap K K' = a ≫ f := hK.lift_fst _ _ _
  have h' : IsPullback a (c ≫ Spec.algebraMap R' K')
      (f ≫ Spec.algebraMap R K) (Spec.algebraMap R R') := by rwa [hcb]
  have hpb : IsPullback a c f (Spec.algebraMap K K') := h'.of_bot hca.symm hK
  have := SeparableReducedBaseChange.isReduced_pullback K K' f
  exact isReduced_of_isOpenImmersion hpb.isoPullback.hom

end Langlands.GroupScheme.Descent
