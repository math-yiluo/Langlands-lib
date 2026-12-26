import Langlands.Stabilization.Ordinary.RealizedLevels
import Langlands.Stabilization.Ordinary.RealizedTarget

/-! # Target tensors at the levels of a central datum of the auxiliary group -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary CentralFibre Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.RealizedTests Langlands.RestrictedTensor

namespace Langlands.Stabilization.Ordinary.RealizedLevels

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType

namespace Target

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character} (T : TransferSetup R ζ)

/-- A place is good for the target tests exactly when it is good for the tests
built from the target levels. -/
theorem good_iff (p : FinitePlace F) : (TargetLevels.tests T).Good p ↔ T.target.Good p := by
  constructor
  · rintro ⟨_, hh, hu, ho⟩
    refine ⟨inferInstance, fun _ => hh _, fun _ z hz => hu _ z hz, fun _ => ho _⟩
  · rintro ⟨_, hh, hu, ho⟩
    refine ⟨⟨fun a b => (LocalLabels.finiteIndex_eq T p a).trans (LocalLabels.finiteIndex_eq T p b).symm⟩,
      fun j => ?_, fun j z hz => ?_, fun j => ?_⟩
    · obtain rfl := LocalLabels.finiteIndex_eq T p j
      exact hh ()
    · obtain rfl := LocalLabels.finiteIndex_eq T p j
      exact hu () z hz
    · obtain rfl := LocalLabels.finiteIndex_eq T p j
      exact ho ()

/-- The comparison of blocks carries the target unit to the unit of the tests built
from the target levels. -/
theorem block_unit {p : FinitePlace F} (hp : T.target.Good p) :
    TargetLevels.block T (some p) (T.target.unit (some p)) =
      (TargetLevels.tests T).unit (some p) := by
  have hq := (good_iff T p).mpr hp
  change TargetLevels.place T (.inr p) _ = _
  rw [PlaceTests.unit, PlaceTests.unit, dite_eq_left hp, dite_eq_left hq]
  funext j
  obtain rfl := LocalLabels.finiteIndex_eq T p j
  exact TargetLevels.place_apply T _ _

/-- Tensor extension by the units commutes with the comparison of target tensors,
when all added places are good. -/
theorem toLevels_transition {V W : Finset (Place F)} (h : V ⊆ W)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → T.target.Good p)
    (g : T.target.At V) :
    TargetLevels.toLevels T W (transition T.target.unit (blocks_mono h) g) =
      transition (TargetLevels.tests T).unit (blocks_mono h) (TargetLevels.toLevels T V g) := by
  induction g using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, TargetLevels.toLevels, PiTensorProduct.map_tprod, transition_tprod]
    congr 2
    funext b
    simp only [RestrictedTensor.extend]
    split_ifs with hb
    · rfl
    · obtain ⟨(_ | p), hp⟩ := b
      · exact absurd (none_mem_blocks V) hb
      · exact block_unit T (hg p ((some_mem_blocks W p).mp hp)
          (fun hv => hb ((some_mem_blocks V p).mpr hv)))
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, map_add]

variable {A : CentralDatum F (T.aux.H.component T.aux.index).G}
  (hF : FitsStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels)
  (hA : Matches T.central.torus T.targetCharacter T.aux.index A)
  (hK : ArchFits (coordinates T.targetLevels T.targetCharacter) T.aux.index A)

/-- The realization of target tensors in the tests of a level of a central datum
on the designated auxiliary component. -/
def realize (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V) : T.target.At L.V →ₗ[ℂ] L.space :=
  (RealizedLevels.realize hF hA hK L harch).comp (TargetLevels.toLevels T L.V)

theorem realize_apply (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V) (g : T.target.At L.V) :
    (realize T hF hA hK L harch g).val =
      level (coordinates T.targetLevels T.targetCharacter) T.aux.index L (TargetLevels.toLevels T L.V g) :=
  rfl

/-- Restricting a level tensor to the distinguished summand leaves all its values
on the designated global component unchanged. -/
theorem realize_ofLevels (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V)
    (f : (TargetLevels.tests T).At L.V) :
    realize T hF hA hK L harch (TargetLevels.ofLevels T L.V f) =
      RealizedLevels.realize hF hA hK L harch f := by
  apply Subtype.ext
  funext y
  rw [realize_apply, RealizedLevels.realize_apply, level_eq_pointEval _ _ _ _ harch,
    level_eq_pointEval _ _ _ _ harch]
  exact TargetLevels.pointEval_toLevels T harch _ f

/-- The two realizations have the same range on the designated component. -/
theorem range_realize (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V) :
    LinearMap.range (realize T hF hA hK L harch) =
      LinearMap.range (RealizedLevels.realize hF hA hK L harch) := by
  apply le_antisymm
  · exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨f, rfl⟩
    exact ⟨_, realize_ofLevels T hF hA hK L harch f⟩

/-- Tensor extension of target tensors by the local units is compatible with the
common section. -/
theorem lift_transition
    (hE : EnlargementStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels)
    {L M : A.Level} (h : L.V ⊆ M.V) (harch : ∀ w, Sum.inl w ∈ L.V)
    (hL : OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index L)
    (hM : OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → T.target.Good p)
    (g : T.target.At L.V) :
    M.lift (realize T hF hA hK M (fun w => h (harch w))
        (transition T.target.unit (blocks_mono h) g)) =
      L.lift (realize T hF hA hK L harch g) := by
  change M.lift (RealizedLevels.realize hF hA hK M (fun w => h (harch w))
      (TargetLevels.toLevels T M.V (transition T.target.unit (blocks_mono h) g))) = _
  rw [toLevels_transition T h hg]
  exact RealizedLevels.lift_transition hF hA hK hE h harch hL hM
    (fun p hp hq => (good_iff T p).mpr (hg p hp hq)) _

/-- Coverage of finitely many norm-one Hecke tests on the auxiliary group by
realized target tensors at one common level past a prescribed finite set. -/
theorem covers_finite
    (hC : CoverageStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels)
    {E : Finset (Place F)} (hE : ∀ w, Sum.inl w ∈ E)
    (hV : ∀ V : Finset (Place F), E ⊆ V ->
      ∃ L : A.Level, L.V = V ∧ OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index L)
    {J : Type*} [Fintype J] (f : J → A.D.normOne) :
    ∃ (L : A.Level) (hL : E ⊆ L.V),
      OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index L ∧
      ∀ j, ∃ g : L.space, g ∈ (realize T hF hA hK L (fun w => hL (hE w))).range ∧
        A.project (f j) = (L.adelic g).val := by
  obtain ⟨L, hL, ho, hc⟩ := RealizedLevels.covers_finite hF hA hK hC hE hV f
  refine ⟨L, hL, ho, fun j => ?_⟩
  obtain ⟨g, hg, he⟩ := hc j
  exact ⟨g, (range_realize T hF hA hK L _).symm ▸ hg, he⟩

end Target
end Langlands.Stabilization.Ordinary.RealizedLevels
