import Langlands.Geometry.Building.TorusFiltration.GaloisStability

/-! # Torus coefficient transport across the common unramified field -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]

local notation "Kₗ" => inertiaFixedField l
local notation "Kꜰ" => inertiaFixedField F
local notation "Ωₗ" => SeparableClosure l
local notation "Ωꜰ" => SeparableClosure F

section FieldSquare

/-- The morphism on spectra induced by a field isomorphism. -/
abbrev fieldIsoSpecMap {k K : Type u} [Field k] [Field K] (e : k ≃+* K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom e.toRingHom)

private instance fieldIsoTorusAffine {k K : Type u} [Field k] [Field K] (e : k ≃+* K)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine T.X.left] :
    IsAffine ((CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T).X.left := by
  change IsAffine (Limits.pullback T.X.hom (fieldIsoSpecMap e))
  infer_instance

/-- Every induced-torus image in the shallow filtration is transported by
changing sections along a valuation-preserving square of field isomorphisms. -/
theorem map_inducedTorusStandardImages_le_of_fieldIso_square
    (e : Kₗ ≃+* Kꜰ) (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp e.toRingHom = f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (T : CommGroupScheme (Spec (CommRingCat.of Kₗ))) (r : ℝ≥0) :
    (inducedTorusStandardImages l T r).map (baseChangeSectionHom (fieldIsoSpecMap e) T.toGrp) ≤
      inducedTorusStandardImages F ((CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T) r := by
  let b := fieldIsoSpecMap e
  let B := CommGroupScheme.baseChange b
  simp only [inducedTorusStandardImages, Subgroup.map_iSup]
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun g => ?_
  refine le_iSup_of_le (B.obj S)
    (le_iSup_of_le (IsInducedTorus.baseChange_fieldIso e hS)
      (le_iSup_of_le (B.map g) ?_))
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have : IsAffine S.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS.isTorus
  have h := baseChangeSectionHom_mem_extendedCharacterCongruence_fieldIso_square
    e f he _ _ hval S.toGrp r hy
  refine ⟨baseChangeSectionHom b S.toGrp y, h, ?_⟩
  erw [rationalPoints.map_apply, rationalPoints.map_apply]
  exact (baseChangeSectionHom_naturality b (CommGroupScheme.groupHom g) y).symm

/-- Equality of the normalized additive valuations preserves the ordering
of the multiplicative valuations on the two separable closures. -/
theorem sepClosureValuation_isEquiv_of_addValuation
    (f : Ωₗ ≃+* Ωꜰ)
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z) :
    (sepClosureValuation l).IsEquiv ((sepClosureValuation F).comap f.toRingHom) := by
  intro x y
  have h : algebraicExtensionAddValuation l Ωₗ y ≤ algebraicExtensionAddValuation l Ωₗ x ↔
      algebraicExtensionAddValuation F Ωꜰ (f y) ≤ algebraicExtensionAddValuation F Ωꜰ (f x) := by
    rw [hval y, hval x]
  rw [algebraicExtensionAddValuation, algebraicExtensionAddValuation,
    logAdditiveValuation_le_iff, logAdditiveValuation_le_iff] at h
  exact h

/-- The valuation comparisons on a splitting field are preserved by the
restriction of the upper field isomorphism. -/
theorem intermediateValuation_isEquiv_of_fieldIso_square
    (e : Kₗ ≃+* Kꜰ) (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp e.toRingHom = f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (L : IntermediateField Kₗ Ωₗ) :
    (intermediateValuation l L).IsEquiv
      ((intermediateValuation F (FieldIsoSquare.conjugateIntermediateField e f he L)).comap
        (FieldIsoSquare.conjugateIntermediateFieldEquiv e f he L).toRingHom) :=
  fun x y => sepClosureValuation_isEquiv_of_addValuation f hval (x : Ωₗ) (y : Ωₗ)

/-- A commuting square preserving the normalized valuations identifies the
valuation subrings of the inertia fields. -/
theorem mem_fixedFieldIntegers_iff_of_fieldIso_square
    (e : Kₗ ≃+* Kꜰ) (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp e.toRingHom = f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (x : Kₗ) :
    x ∈ fixedFieldIntegers l ↔ e x ∈ fixedFieldIntegers F := by
  have hx : (algebraMap Kꜰ Ωꜰ) (e x) = f ((algebraMap Kₗ Ωₗ) x) :=
    DFunLike.congr_fun he x
  change sepClosureValuation l (algebraMap Kₗ Ωₗ x) ≤ 1 ↔
    sepClosureValuation F (algebraMap Kꜰ Ωꜰ (e x)) ≤ 1
  rw [hx]
  simpa only [map_one, Valuation.comap_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe] using
    (sepClosureValuation_isEquiv_of_addValuation f hval (algebraMap Kₗ Ωₗ x) 1)

/-- The restriction of the inertia-field isomorphism to their integer rings. -/
def fixedFieldIntegersEquivOfFieldIsoSquare
    (e : Kₗ ≃+* Kꜰ) (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp e.toRingHom = f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z) :
    fixedFieldIntegers l ≃+* fixedFieldIntegers F :=
  e.restrict (fixedFieldIntegers l) (fixedFieldIntegers F)
    (mem_fixedFieldIntegers_iff_of_fieldIso_square e f he hval)

/-- The zero-depth norm image is transported by the same coefficient change.
The image of a splitting field can be used to calculate the target subgroup. -/
theorem map_localTorusFiltration_zero_le_of_fieldIso_square
    (e : Kₗ ≃+* Kꜰ) (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp e.toRingHom = f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (T : CommGroupScheme (Spec (CommRingCat.of Kₗ))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp)
    (hT' : IsTorus ((CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T).toGrp) :
    (localTorusFiltration l T hT 0).map (baseChangeSectionHom (fieldIsoSpecMap e) T.toGrp) ≤
      localTorusFiltration F ((CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T) hT' 0 := by
  let B := CommGroupScheme.baseChange (fieldIsoSpecMap e)
  let S := localTorusSplittingData l T hT
  let L' := FieldIsoSquare.conjugateIntermediateField e f he S.L
  let f' := FieldIsoSquare.conjugateIntermediateFieldEquiv e f he S.L
  have hcomm := FieldIsoSquare.conjugateIntermediateFieldEquiv_commutes e f he S.L
  have hsplit : IsSplitTorus (baseChanged Kꜰ L' (B.obj T).toGrp) :=
    isSplitTorus_fieldIso_square e f' hcomm T S.splits
  rw [localTorusFiltration_zero l S.L T hT S.splits,
    localTorusFiltration_zero F L' (B.obj T) hT' hsplit]
  exact map_torusNormIwahori_le_fieldIso_square e f' hcomm
    (intermediateValuation l S.L) (intermediateValuation F L')
    (intermediateValuation_isEquiv_of_fieldIso_square e f he hval S.L) T

end FieldSquare

end Langlands.Geometry.Building
