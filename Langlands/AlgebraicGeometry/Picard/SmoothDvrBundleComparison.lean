import Langlands.AlgebraicGeometry.Picard.DiscreteValuationRingSelfProductLineBundleExtensionProof
import Langlands.AlgebraicGeometry.Picard.VerticalLineBundleClasses
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks

/-! # Extending line-bundle classes across a smooth connected trait -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R))
  [Smooth p]

/-- A line bundle over the generic fibre of a smooth scheme over a DVR extends. -/
theorem exists_lineBundle_extension_of_smoothDvr
    {Y : Scheme.{u}} (j : Y ⟶ X) (q : Y ⟶ Spec (CommRingCat.of K))
    (h : IsPullback j q p (Spec.algebraMap R K)) (M : LineBundle Y) :
    ∃ B : LineBundle X, Nonempty (((LineBundle.pullback j).obj B).obj ≅ M.obj) := by
  have : IsOpenImmersion (Spec.algebraMap R K) := isOpenImmersion_spec_fractionRing_of_dvr R K
  have : IsOpenImmersion j := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact openImmersionLineBundleExtension X Y j (fun x _ => smoothDVR_factorialStalks R X p x) M

local notation "Pic" => LineBundle.IsoClasses pullbackTensorComparisonIsIso
local notation "pull" => LineBundle.pullbackHom pullbackTensorComparisonIsIso
local notation "cls" => LineBundle.isoClass pullbackTensorComparisonIsIso

/-- For a smooth, quasi-compact and separated scheme with geometrically connected fibres
and a section over a DVR, restriction to the generic fibre is injective on line-bundle classes. -/
theorem smoothDvr_generic_pullback_injective
    [QuasiCompact p] [IsSeparated p] [GeometricallyConnected p]
    (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ p = 𝟙 _)
    {Y : Scheme.{u}} (j : Y ⟶ X) (q : Y ⟶ Spec (CommRingCat.of K))
    (h : IsPullback j q p (Spec.algebraMap R K)) :
    Function.Injective (pull j) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsIntegral X := isIntegral_of_smooth_geometricallyConnected p
  have : GeometricallyIntegral p := geometricallyIntegral_of_smooth_geometricallyConnected p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  let S := Spec (CommRingCat.of R)
  let i := pullback.fst p (Spec.algebraMap R K)
  let u := h.isoPullback.inv
  have hu : u ≫ j = i := h.isoPullback_inv_fst
  apply (injective_iff_map_eq_one (pull j)).mpr
  intro c hc
  have hci : pull i c = 1 := by
    rw [← hu, ← LineBundle.pullbackHom_comp, hc, map_one]
  have heq : c = pull (p ≫ s) c := by
    apply VerticalLineBundle.eq_pullback_section_of_fractionField (K := K) p s hs
      (fun x => smoothDVR_factorialStalks R S (𝟙 S) x)
      (smoothDVR_factorialStalks R X p) (𝟙 S) rfl
    rw [Category.comp_id]
    exact hci
  rw [heq, ← LineBundle.pullbackHom_comp,
    VerticalLineBundle.isoClass_eq_one_on_localSpec (pull s c), map_one]

end Langlands.AlgebraicGeometry.Picard
