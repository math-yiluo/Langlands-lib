import Langlands.Covering.KazhdanPatterson.KPCellExponentMatch
import Langlands.Covering.KazhdanPatterson.KPLiftRingEquiv
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.Group.GL.IwasawaSphericalFunction
import Langlands.Representation.Conductor.SphericalCyclicity.Parahoric

/-! # Regular-cell exponents under change of local field model -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open Conductor BaseChange Hecke.TestFunction HarmonicAnalysis _root_.MeasureTheory
open ValuativeRel
open private diag_val diag_of_levi from Langlands.Covering.KazhdanPatterson.KPRegularCell
attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F E : Type} [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (e : F ≃+* E) (he : Continuous e) (he' : Continuous e.symm) {r : ℕ}
local notation "B" => singletons (r+1)
local notation "L" => GeneralLinear (r+1) F
local notation "M" => GeneralLinear (r+1) E
local notation "C" => BaseChange.generalLinearRingEquiv (n := r+1) e he he'

/-- Coordinatewise transport of a diagonal tuple. -/
def kpCellMap (a : Fin (r+1) → Fˣ) : Fin (r+1) → Eˣ := fun i => Units.map e.toMonoidHom (a i)

set_option maxHeartbeats 900000 in
private theorem level_map {ϖ : Fˣ} (ho : FML.ord F (ϖ : F) = 1) {x : L}
    (hx : x ∈ (B).leviCongruenceOpenSubgroup F) : C x ∈ (B).leviCongruenceOpenSubgroup E := by
  obtain ⟨m, hm, j, hj, h⟩ := ((B).mem_leviCongruenceSubgroup_iff F x).mp hx
  obtain ⟨u, rfl⟩ := diag_of_levi hm.2
  have hdiag : C (diagonalUnits u) ∈ (B).leviCongruenceOpenSubgroup E := by
    have hd : C (diagonalUnits u) = diagonalUnits (kpCellMap e u) := generalLinearRingEquiv_diagonalUnits e u
    rw [hd]
    apply kpRegularCell_diagonal_unit
    intro i
    change valuation E (e (u i : F)) = 1
    have hi := diag_val u hm.1 i
    apply le_antisymm ((LocalField.valuation_le_one_map_iff e he he' _).mpr hi.le)
    exact le_of_not_gt fun hl => hi.not_lt ((LocalField.valuation_lt_one_map_iff e he he' _).mp hl)
  rw [h, map_mul]
  apply ((B).leviCongruenceOpenSubgroup E).mul_mem hdiag
  apply (B).principalLevel_le_leviCongruenceSubgroup E
  have ho' : FML.ord E ((Units.map e.toMonoidHom ϖ : Eˣ) : E) = 1 :=
    (LocalField.ord_map e he he' _).trans ho
  rw [SphericalCyclicity.mem_principalLevelSubgroup_iff (PositiveSpherical.isUniformizingElement_of_ord_eq_one ho'),
    ← map_inv]
  rw [SphericalCyclicity.mem_principalLevelSubgroup_iff (PositiveSpherical.isUniformizingElement_of_ord_eq_one ho)] at hj
  have hentry (g : L) (i k : Fin (r+1)) : (C g).val i k - (1 : Matrix (Fin (r+1)) (Fin (r+1)) E) i k =
      e (g.val i k - (1 : Matrix (Fin (r+1)) (Fin (r+1)) F) i k) := by
    rw [BaseChange.generalLinearRingEquiv_apply_apply, map_sub]
    simp [Matrix.one_apply]
  simpa only [hentry, pow_one, Units.coe_map, show e.toMonoidHom (ϖ : F) = e (ϖ : F) from rfl,
    LocalField.valuation_le_map_iff e he he'] using hj

theorem kpCellLevel_map_iff {ϖ : Fˣ} (ho : FML.ord F (ϖ : F) = 1) (x : L) :
    C x ∈ (B).leviCongruenceOpenSubgroup E ↔ x ∈ (B).leviCongruenceOpenSubgroup F := by
  refine ⟨fun hx => ?_, level_map e he he' ho⟩
  have ho' : FML.ord E ((Units.map e.toMonoidHom ϖ : Eˣ) : E) = 1 :=
    (LocalField.ord_map e he he' _).trans ho
  have h : (C).symm (C x) ∈ (B).leviCongruenceOpenSubgroup F := level_map e.symm he' he ho' hx
  rwa [ContinuousMulEquiv.symm_apply_apply] at h

theorem kpRegularCell_map_iff {ϖ : Fˣ} (ho : FML.ord F (ϖ : F) = 1) (a : Fin (r+1) → Fˣ) (x : L) :
    C x ∈ kpRegularCell (kpCellMap e a) ↔ x ∈ kpRegularCell a := by
  have hd : C (diagonalUnits a) = diagonalUnits (kpCellMap e a) := generalLinearRingEquiv_diagonalUnits e a
  rw [kpRegularCell, kpRegularCell, mem_doubleCosetSet, mem_doubleCosetSet, ← hd]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    obtain ⟨i, rfl⟩ := (C).surjective i
    obtain ⟨j, rfl⟩ := (C).surjective j
    exact ⟨i, (kpCellLevel_map_iff e he he' ho i).mp hi, j, (kpCellLevel_map_iff e he he' ho j).mp hj,
      (C).injective (by rw [h, map_mul, map_mul])⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨_, level_map e he he' ho hi, _, level_map e he he' ho hj, by rw [map_mul, map_mul]⟩

theorem kpRegularCellTest_map {ϖ : Fˣ} (ho : FML.ord F (ϖ : F) = 1) (a : Fin (r+1) → Fˣ) :
    pullback (C).symm.toHomeomorph (kpRegularCellTest a) = kpRegularCellTest (kpCellMap e a) := by
  ext x
  obtain ⟨x, rfl⟩ := (C).surjective x
  change kpRegularCellTest a ((C).symm (C x)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  have hd : kpWeylDiscriminantFactor (diagonalUnits (kpCellMap e a)) =
      kpWeylDiscriminantFactor (diagonalUnits a) := by
    rw [← kpWeylDiscriminantFactor_ringEquiv e he he' (diagonalUnits a), generalLinearRingEquiv_diagonalUnits]
    rfl
  have hm := kpRegularCell_map_iff e he he' ho a x
  change (kpWeylDiscriminantFactor (diagonalUnits a) : ℂ)⁻¹ *
    (kpRegularCell a).indicator (fun _ => (1 : ℂ)) x =
    (kpWeylDiscriminantFactor (diagonalUnits (kpCellMap e a)) : ℂ)⁻¹ *
    (kpRegularCell (kpCellMap e a)).indicator (fun _ => (1 : ℂ)) (C x)
  by_cases hx : x ∈ kpRegularCell a
  · rw [hd, Set.indicator_of_mem hx, Set.indicator_of_mem (hm.mpr hx)]
  · rw [hd, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hm.mp hx)]

set_option maxHeartbeats 1500000 in
/-- Pullback across a continuous field equivalence preserves the entire multiset
of exponents at corresponding uniformizers. -/
theorem kpCellExponents_transport {ϖ : Fˣ} (ho : FML.ord F (ϖ : F) = 1)
    (hϖ : valuation F (ϖ : F) < 1)
    (hϖ' : valuation E ((Units.map e.toMonoidHom ϖ : Eˣ) : E) < 1)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ M V) (ρ : Representation ℂ L W) (hπ : IsAdmissible π) (hρ : IsAdmissible ρ)
    (f : Representation.Equiv (π.comp (C).toMonoidHom) ρ) :
    kpCellExponents hϖ' π hπ = kpCellExponents hϖ ρ hρ := by
  let : MeasurableSpace L := borel _
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace M := borel _
  let : BorelSpace M := ⟨rfl⟩
  let μ := (Measure.haar : Measure L)
  let := (C).isHaarMeasure_map μ
  let J := (B).leviCongruenceOpenSubgroup F
  let K := (B).leviCongruenceOpenSubgroup E
  have hm : (μ.map C).real (K : Set M) = μ.real (J : Set L) := by
    have hp : (C) ⁻¹' (K : Set M) = (J : Set L) := Set.ext (kpCellLevel_map_iff e he he' ho)
    rw [Measure.real, Measure.map_apply (show Measurable (C) from (C).continuous.measurable) K.isOpen.measurableSet, hp]
    rfl
  have hm0 : (μ.real (J : Set L) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (ne_of_gt (J.isOpen.measure_pos μ ⟨1, J.one_mem⟩))
      ((B).isCompact_leviCongruenceOpenSubgroup F).measure_ne_top).ne'
  have hs := isAdmissible_comp_continuousMulEquiv π C hπ
  have hf := Character.distribution_eq_of_equivariant μ (π.comp (C).toMonoidHom) hs ρ hρ
    f.toLinearEquiv (f.toIntertwiningMap.isIntertwining _ _)
  apply kpCellCharacterSum_injective
  funext w
  have hu : kpCellMap e (uniformizerDiagonal ϖ w.val) =
      uniformizerDiagonal (Units.map e.toMonoidHom ϖ) w.val := funext fun i =>
    map_zpow (Units.map e.toMonoidHom) ϖ (w.val i)
  have hd := DFunLike.congr_fun hf (kpRegularCellTest (uniformizerDiagonal ϖ w.val))
  rw [BaseChange.distribution_comp_equiv C μ π hπ hs, kpRegularCellTest_map e he he' ho,
    hu, kpRegularCell_expansion _ hϖ', kpRegularCell_expansion _ hϖ, hm] at hd
  exact mul_left_cancel₀ hm0 hd

end Langlands.KazhdanPatterson
