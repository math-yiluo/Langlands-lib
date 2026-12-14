import Langlands.Covering.KazhdanPatterson.KPColumnFunctionalSmooth
import Langlands.Group.GL.MirabolicModularCharacterProof
import Langlands.LocalField.ValuativeInfinite

/-! # Square sums on determinant slices of the mirabolic group -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open MeasureTheory HarmonicAnalysis Filter GeneralLinear.Mirabolic ValuativeRel
open AllField.Derivative.Mirabolic (latticeBox isCompact_latticeBox isOpen_latticeBox)
open scoped _root_.Topology Matrix ENNReal NNReal

variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The absolute determinant of the linear part. -/
abbrev Cover.size (C : Cover F m E) (g : E) : ℝ≥0 :=
  (LocalFieldData.ofInstances F).normalizedAbsHom (C.linearPart g).val.det

/-- Bounded square sums of each coefficient over separated families at fixed
absolute determinant. The separation is tested in the projected group. -/
def HasSquareBound (C : Cover F m E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V) : Prop :=
  ∀ (v : V) (N : Set (GeneralLinear.mirabolic m F)), N ∈ 𝓝 1 → ∀ t : ℝ≥0,
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (ι : Type) [Fintype ι] (g : ι → E),
      (∀ i, C.size (g i) = t) →
      (∀ i j, (C.proj (g i))⁻¹ * C.proj (g j) ∈ N → i = j) →
      ∑ i, ‖ℓ (ρ (g i) v)‖ₑ ^ 2 ≤ B

variable {C : Cover F m E} {ρ : Representation ℂ E V} {ℓ : Module.Dual ℂ V}

omit [IsTopologicalGroup E] in
theorem Cover.size_mul (g h : E) : C.size (g*h) = C.size g * C.size h := by
  simp only [Cover.size, map_mul, Units.val_mul, Matrix.det_mul]

omit [IsTopologicalGroup E] in
theorem HasSquareBound.translate (h : HasSquareBound C ρ ℓ) (b : E) :
    HasSquareBound C ρ (ℓ.comp (ρ b)) := by
  intro v N hN t
  obtain ⟨B,hB,hb⟩ := h v N hN (C.size b * t)
  refine ⟨B,hB,fun ι _ g hg hs => ?_⟩
  have he := hb ι (fun i => b * g i) (fun i => by rw [Cover.size_mul, hg])
    (fun i j hij => hs i j (by simpa only [map_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left] using hij))
  simpa only [map_mul, Module.End.mul_apply, LinearMap.comp_apply] using he

variable (C' : Cover F (m+1) E)

omit [IsTopologicalGroup E] in
@[simp] theorem Cover.size_shift (d : Fin (m+1) → F) : C'.size (C'.shift d) = 1 := by
  have he : C'.linearPart (C'.shift d) = 1 := by
    change projection (C'.proj (C'.column _)) = 1
    rw [C'.proj_column, projection_radicalElement]
  simp [Cover.size, he]

omit [IsTopologicalGroup E] in
@[simp] theorem Cover.size_predecessor (g : C'.predecessorSubgroup) :
    C'.size g.val = C'.predecessor.size g := by
  unfold Cover.size
  rw [C'.linearPart_predecessor]
  exact congrArg (fun x : Fˣ => (LocalFieldData.ofInstances F).normalizedAbsHom x.val)
    (determinant_projection (C'.predecessor.proj g))

omit [IsTopologicalGroup E] [IsNonarchimedeanLocalField F] [ValuativeRel F] in
theorem Cover.lastColumn_shift_diff (a b : Fin (m+1) → F) :
    lastColumn ((C'.proj (C'.shift a))⁻¹ * C'.proj (C'.shift b)) = b-a := by
  have he : (C'.shift a)⁻¹ * C'.shift b = C'.shift (b-a) := by
    rw [inv_mul_eq_iff_eq_mul, ← C'.shift_add, add_sub_cancel]
  rw [← map_inv, ← map_mul, he, Cover.shift, C'.proj_column, lastColumn_radicalElement]

private theorem infinite_column_quotient (U : AddSubgroup (Fin (m+1) → F))
    (hU : IsCompact (U : Set (Fin (m+1) → F))) : Infinite ((Fin (m+1) → F) ⧸ U) := by
  classical
  refine ⟨fun h => ?_⟩
  let r : ((Fin (m+1) → F) ⧸ U) → (Fin (m+1) → F) := Quotient.out
  have he : (⋃ i, (fun x => r i + x) '' (U : Set (Fin (m+1) → F))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let i : ((Fin (m+1) → F) ⧸ U) := x
    refine Set.mem_iUnion.mpr ⟨i, x - r i, ?_, add_sub_cancel _ _⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mp
    exact (Quotient.out_eq i).symm
  have hc : IsCompact (Set.univ : Set (Fin (m+1) → F)) := he ▸
    isCompact_iUnion (fun i => hU.image (continuous_const.add continuous_id))
  have hf := hc.image (continuous_apply (0 : Fin (m+1)))
  rw [Set.image_univ, Set.range_eq_univ.mpr (fun x => ⟨fun _ => x,rfl⟩)] at hf
  let : CompactSpace F := isCompact_univ_iff.mp hf
  have : Finite F := DivisionRing.finite_of_compactSpace_of_t2Space
  let : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  exact not_finite F

/-- A nonzero functional with bounded square sums detects a column difference. -/
def KPMirabolicSquareBoundStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (m : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V),
    HasSquareBound C ρ ℓ → ℓ ≠ 0 → ∃ d v, ℓ (ρ (C.shift d) v) ≠ ℓ v

theorem kpMirabolicSquareBound : KPMirabolicSquareBoundStatement := by
  intro F _ _ _ _ m E _ _ _ V _ _ C ρ ℓ hs hℓ
  classical
  by_contra! h
  obtain ⟨v,hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra! hn
    exact hℓ (LinearMap.ext hn)
  let T := LocalFieldData.ofInstances F
  let U := latticeBox T (m+1) 0
  let := infinite_column_quotient U (isCompact_latticeBox T _ _)
  let N := lastColumn ⁻¹' (U : Set (Fin (m+1) → F))
  have hN : N ∈ 𝓝 1 := ((isOpen_latticeBox T _ _).preimage continuous_lastColumn).mem_nhds
    (by change lastColumn _ ∈ U; rw [lastColumn_one]; exact U.zero_mem)
  obtain ⟨B,hB,hb⟩ := hs v N hN 1
  have hbound (n : ℕ) : (n : ℝ≥0∞) * ‖ℓ v‖ₑ ^ 2 ≤ B := by
    let e := Infinite.natEmbedding ((Fin (m+1) → F) ⧸ U)
    let d (i : Fin n) : Fin (m+1) → F := (e i.val).out
    have he := hb (Fin n) (fun i => C.shift (d i)) (fun i => C.size_shift _) (by
      intro i j hij
      change lastColumn _ ∈ U at hij
      rw [C.lastColumn_shift_diff] at hij
      have heq : (d j : (Fin (m+1) → F) ⧸ U) = d i := QuotientAddGroup.eq_iff_sub_mem.mpr hij
      exact Fin.ext (e.injective ((Quotient.out_eq (e i.val)).symm.trans
        (heq.symm.trans (Quotient.out_eq (e j.val))))))
    simpa [h, nsmul_eq_mul] using he
  have hu := iSup_le hbound
  rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul (by simp [hv])] at hu
  exact hB (top_unique hu)

end Langlands.KazhdanPatterson.MirabolicRank
