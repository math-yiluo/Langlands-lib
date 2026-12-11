import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.InducingCharacterTermInvarianceProof
import Langlands.Representation.RealReductive.ParabolicDiscriminant
import Langlands.Representation.RealReductive.ParabolicLeviSliceCoordinates

/-! # The inducing character on the Levi slice -/

noncomputable section

open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set
open scoped Topology

set_option autoImplicit false

namespace MeasureTheory

/-- Local integrability is preserved by adding a product coordinate whose measure is finite
on compact sets. -/
theorem LocallyIntegrable.comp_fst_prod {X Y E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [LocallyCompactSpace Y] [NormedAddCommGroup E] {μ : Measure X} [SFinite μ] (ν : Measure Y)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] {f : X → E} (hf : LocallyIntegrable f μ) :
    LocallyIntegrable (fun p : X × Y => f p.1) (μ.prod ν) := by
  intro p
  obtain ⟨U, hU, hi⟩ := hf p.1
  obtain ⟨V, hV, hV'⟩ := exists_compact_mem_nhds p.2
  let : IsFiniteMeasure (ν.restrict V) :=
    isFiniteMeasure_restrict.mpr (hV.measure_lt_top (μ := ν)).ne
  refine ⟨U ×ˢ V, prod_mem_nhds hU hV', ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict]
  exact hi.comp_fst (ν.restrict V)

end MeasureTheory

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "L" => P.leviSlice
local notation "M₀" => P.zeroLevi.zeroGroup

/-- The zero Levi component of an element of the Levi slice, valued in `⁰M`. -/
def leviSliceZeroLevi (z : L) : M₀ :=
  P.zeroLeviZeroGroupEquiv.symm (P.zeroLeviPart (P.leviSliceToLevi z))

theorem continuous_leviSliceZeroLevi : Continuous P.leviSliceZeroLevi :=
  P.zeroLeviZeroGroupEquiv.symm.continuous.comp
    (P.continuous_zeroLeviPart.comp P.continuous_leviSliceToLevi)

@[simp] theorem leviSliceZeroLevi_coordinates (m : M₀) (H : P.splitPartSlice) :
    P.leviSliceZeroLevi (P.leviSliceCoordinates (P.zeroLeviZeroGroupEquiv m, H)) = m := by
  have he := P.leviSliceCoordinates_symm_fst
    (P.leviSliceCoordinates (P.zeroLeviZeroGroupEquiv m, H))
  rw [P.leviSliceCoordinates.symm_apply_apply] at he
  rw [leviSliceZeroLevi, ← he]
  exact P.zeroLeviZeroGroupEquiv.symm_apply_apply m

variable (Θδ : ↥P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual)

/-- The inducing character times `e^{ν(H)}` on the Levi-regular slice, extended by zero. -/
def inducingCharacterLeviSlice (z : L) : ℂ := by
  classical
  exact if P.leviGroup.IsRegular (P.leviSliceToLevi z) then
    Complex.exp (ν (P.splitCoord (P.leviSliceToLevi z))) * Θδ (P.leviSliceZeroLevi z)
  else 0

theorem inducingCharacterLeviSlice_of_regular {z : L}
    (hz : P.leviGroup.IsRegular (P.leviSliceToLevi z)) :
    P.inducingCharacterLeviSlice Θδ ν z =
      Complex.exp (ν (P.splitCoord (P.leviSliceToLevi z))) * Θδ (P.leviSliceZeroLevi z) :=
  ite_eq_left hz

theorem inducingCharacterLeviSlice_of_not_regular {z : L}
    (hz : ¬ P.leviGroup.IsRegular (P.leviSliceToLevi z)) :
    P.inducingCharacterLeviSlice Θδ ν z = 0 :=
  ite_eq_right hz

theorem leviGroup_isRegular_of_isRegular_leviSlice (hR : R.IsConnectedRealPoints) {z : L}
    (hz : R.IsRegular (z : G)) : P.leviGroup.IsRegular (P.leviSliceToLevi z) := by
  intro hzero
  have hd := P.abs_weylDiscriminant_levi hR (P.leviSliceToLevi z)
  rw [hzero, abs_zero, mul_zero] at hd
  exact hz (abs_eq_zero.mp hd)

theorem inducingCharacterTerm_leviSlice (z : L) :
    P.inducingCharacterTerm Θδ ν (P.leviSliceToLevi z) =
      (Real.sqrt |P.leviGroup.weylDiscriminant (P.leviSliceToLevi z)| : ℂ) *
        P.inducingCharacterLeviSlice Θδ ν z := by
  let l := P.leviSliceToLevi z
  have hM : P.zeroLeviPart l ∈ P.zeroLevi.zeroGroup :=
    P.zeroLevi_zeroGroup_eq_top ▸ Subgroup.mem_top _
  classical
  change (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) *
    (if hm : P.zeroLeviPart l ∈ P.zeroLevi.zeroGroup then Θδ ⟨_, hm⟩ else 0) *
      Complex.exp (ν (P.splitCoord l)) = _
  rw [dite_eq_left hM]
  by_cases hz : P.leviGroup.IsRegular l
  · rw [P.inducingCharacterLeviSlice_of_regular Θδ ν hz]
    change _ = _ * (Complex.exp (ν (P.splitCoord l)) * Θδ ⟨_, hM⟩)
    rw [mul_assoc, mul_comm (Θδ ⟨_, hM⟩)]
  · have hd : P.leviGroup.weylDiscriminant l = 0 := not_not.mp hz
    change _ = (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) * _
    simp [hd]

theorem inducingCharacterLeviSlice_conj
    (hconj : ∀ z y : P.leviSubgroup,
      P.inducingCharacterTerm Θδ ν (y * z * y⁻¹) = P.inducingCharacterTerm Θδ ν z)
    (y z : L) :
    P.inducingCharacterLeviSlice Θδ ν (y * z * y⁻¹) = P.inducingCharacterLeviSlice Θδ ν z := by
  let l := P.leviSliceToLevi z
  let k := P.leviSliceToLevi y
  have hp : P.leviSliceToLevi (y * z * y⁻¹) = k * l * k⁻¹ := by simp [k, l]
  have hd : P.leviGroup.weylDiscriminant (P.leviSliceToLevi (y * z * y⁻¹)) =
      P.leviGroup.weylDiscriminant l := hp ▸ P.leviGroup.weylDiscriminant_mul_mul_inv k l
  by_cases hz : P.leviGroup.IsRegular l
  · have hn : (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hz)).ne'
    apply mul_left_cancel₀ hn
    rw [← P.inducingCharacterTerm_leviSlice Θδ ν z, ← hd,
      ← P.inducingCharacterTerm_leviSlice Θδ ν, hp, hconj]
  · have hyz : ¬ P.leviGroup.IsRegular (P.leviSliceToLevi (y * z * y⁻¹)) := by
      change ¬ P.leviGroup.weylDiscriminant _ ≠ 0
      rwa [hd]
    rw [P.inducingCharacterLeviSlice_of_not_regular Θδ ν hyz,
      P.inducingCharacterLeviSlice_of_not_regular Θδ ν hz]

theorem continuousOn_inducingCharacterLeviSlice
    (hΘ : ContinuousOn Θδ {m : M₀ | P.zeroLevi.IsRegular (m : P.zeroLeviSubgroup)}) :
    ContinuousOn (P.inducingCharacterLeviSlice Θδ ν)
      {z : L | P.leviGroup.IsRegular (P.leviSliceToLevi z)} := by
  have hν : Continuous (fun H : P.splitPart => ν H) :=
    (ν : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional
  have hE := Complex.continuous_exp.comp
    (hν.comp (P.continuous_splitCoord.comp P.continuous_leviSliceToLevi))
  have hmap : MapsTo P.leviSliceZeroLevi {z : L | P.leviGroup.IsRegular (P.leviSliceToLevi z)}
      {m : M₀ | P.zeroLevi.IsRegular (m : P.zeroLeviSubgroup)} :=
    fun z hz => (P.leviGroup_isRegular_iff (P.leviSliceToLevi z)).mp hz
  have hM := hΘ.comp P.continuous_leviSliceZeroLevi.continuousOn hmap
  exact (hE.continuousOn.mul hM).congr
    (fun z hz => P.inducingCharacterLeviSlice_of_regular Θδ ν hz)

theorem continuousOn_inducingCharacterLeviSlice_of_isConnectedRealPoints
    (hR : R.IsConnectedRealPoints)
    (hΘ : ContinuousOn Θδ {m : M₀ | P.zeroLevi.IsRegular (m : P.zeroLeviSubgroup)}) :
    ContinuousOn (P.inducingCharacterLeviSlice Θδ ν) {z : L | R.IsRegular (z : G)} :=
  (P.continuousOn_inducingCharacterLeviSlice Θδ ν hΘ).mono
    (fun _ hz => P.leviGroup_isRegular_of_isRegular_leviSlice hR hz)

variable [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]

/-- The inducing character is locally integrable for its defining measure on `⁰M`. -/
theorem locallyIntegrable_zeroLeviCharacter
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {μM : Measure M₀}
    {χM : P.zeroLevi.splitComponent →* ℂˣ}
    (hΘ : IsRegularCharacterFunction δ χM μM Θδ) : LocallyIntegrable Θδ μM := by
  let : MeasurableSpace P.zeroLeviSubgroup := borel _
  let : BorelSpace P.zeroLeviSubgroup := ⟨rfl⟩
  let e := P.zeroLevi.fullSliceEquiv P.zeroLevi_zeroGroup_eq_top
  have hi := P.zeroLevi.locallyIntegrable_fullSliceCharacter P.zeroLevi_zeroGroup_eq_top
    P.zeroLevi_lieSplitComponent_eq_bot hΘ
  have he : LocallyIntegrable (Θδ ∘ e.symm ∘ e) μM :=
    (locallyIntegrable_map_homeomorph e.toHomeomorph).mp hi
  simpa only [Function.comp_def, e.symm_apply_apply] using he

variable [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
  [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.leviSlice] [BorelSpace P.leviSlice]
  {μM : Measure P.zeroLevi.zeroGroup} [SFinite μM] (μA : Measure P.splitPartSlice)

theorem locallyIntegrable_leviSliceZeroLevi_comp
    [SFinite μA] [IsFiniteMeasureOnCompacts μA] (hΘ : LocallyIntegrable Θδ μM) :
    LocallyIntegrable (Θδ ∘ P.leviSliceZeroLevi) (P.leviSliceProductMeasure μM μA) := by
  let := P.locallyCompactSpace_splitPartSlice
  let := P.secondCountableTopology_splitPartSlice
  let e := (P.zeroLeviZeroGroupEquiv.toHomeomorph.prodCongr (Homeomorph.refl P.splitPartSlice)).trans
    P.leviSliceCoordinates.toHomeomorph
  have hm : (μM.prod μA).map e = P.leviSliceProductMeasure μM μA :=
    (P.measurePreserving_leviSliceCoordinates μM μA).map_eq
  rw [← hm, locallyIntegrable_map_homeomorph e]
  have he (p : M₀ × P.splitPartSlice) : P.leviSliceZeroLevi (e p) = p.1 :=
    P.leviSliceZeroLevi_coordinates p.1 p.2
  simpa only [Function.comp_def, he] using hΘ.comp_fst_prod μA

theorem locallyIntegrable_inducingCharacterLeviSlice
    [SFinite μA] [IsFiniteMeasureOnCompacts μA] (hΘ : LocallyIntegrable Θδ μM) :
    LocallyIntegrable (P.inducingCharacterLeviSlice Θδ ν) (P.leviSliceProductMeasure μM μA) := by
  let := R.locallyCompactSpace_zeroGroup
  let : LocallyCompactSpace L := P.isClosed_leviSlice.locallyCompactSpace
  let : T2Space G := R.isEmbedding.t2Space
  have hν : Continuous (fun H : P.splitPart => ν H) :=
    (ν : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional
  have hE := Complex.continuous_exp.comp
    (hν.comp (P.continuous_splitCoord.comp P.continuous_leviSliceToLevi))
  have hi := (P.locallyIntegrable_leviSliceZeroLevi_comp Θδ μA hΘ).continuous_mul hE
  let s := {z : L | P.leviGroup.IsRegular (P.leviSliceToLevi z)}
  have hs : IsOpen s := P.leviGroup.isOpen_regularSet.preimage P.continuous_leviSliceToLevi
  classical
  have he : s.indicator (fun z => Complex.exp (ν (P.splitCoord (P.leviSliceToLevi z))) *
      Θδ (P.leviSliceZeroLevi z)) = P.inducingCharacterLeviSlice Θδ ν := by
    funext z
    by_cases hz : P.leviGroup.IsRegular (P.leviSliceToLevi z)
    · rw [indicator_of_mem (show z ∈ s from hz), P.inducingCharacterLeviSlice_of_regular Θδ ν hz]
    · rw [indicator_of_notMem (show z ∉ s from hz),
        P.inducingCharacterLeviSlice_of_not_regular Θδ ν hz]
  rw [← he]
  exact hi.indicator hs.measurableSet

end Langlands.RealReductive.ParabolicPair
