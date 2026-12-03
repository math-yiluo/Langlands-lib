import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Representation.Geometric.CoarseLeviReversal
import Langlands.Representation.Aubert.General.Conjugation

/-! # Block reversal for the standard and opposite covering parabolics -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open OppositeCuspidalJacquetFiltration (leviReverseEquiv reverseMatrix_mul_leviEmbedding
  reverse_leviEmbedding_leviReverseEquiv)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (conjugationEquiv)

attribute [local instance] trivialCoefficientAction

universe u uA

section Levi

variable {F : Type u} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- A lift of the block reversal identifies the covered Levis. -/
theorem kpReverseLevi_mem_iff (w : σ.Extension) (hw : projection σ w = B.reverseMatrix F)
    (x : σ.Extension) : x ∈ leviPreimage B.reverse σ ↔ w * x * w⁻¹ ∈ leviPreimage B σ := by
  have he : projection σ (w * x * w⁻¹) =
      B.reverseMatrix F * projection σ x * (B.reverseMatrix F)⁻¹ := by
    simp only [map_mul, map_inv, hw]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (leviReverseEquiv B).surjective y
    refine ⟨z, ?_⟩
    simpa only [he, ← hy] using (reverseMatrix_mul_leviEmbedding B z).symm
  · rintro ⟨z, hz⟩
    refine ⟨leviReverseEquiv B z, ?_⟩
    change B.reverse.leviEmbedding F (leviReverseEquiv B z) = projection σ x
    rw [reverse_leviEmbedding_leviReverseEquiv, hz, he]
    group

variable (w : σ.Extension) (hw : projection σ w = B.reverseMatrix F)

include hw in
/-- The membership relation for transport from a covered Levi to its reversal. -/
theorem kpLevi_reversal_conjugation (x : σ.Extension) :
    x ∈ leviPreimage B.reverse σ ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ leviPreimage B σ := by
  simpa only [inv_inv] using kpReverseLevi_mem_iff B σ w hw x

end Levi

section Parabolic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 900000 in
/-- Conjugation by a lift of the block reversal takes the upper radical of the reversed
shape to the opposite radical of the original shape. -/
theorem kpOppositeRadical_eq_map_reverse (B : BlockShape r) (w : σ.Extension)
    (hw : projection σ w = B.reverseMatrix F) :
    (@ClosedSemidirect.Triple.U _ _ D.topology (kpParabolicTriple σ D hn B.reverse)).map
      (MulAut.conj w).toMonoidHom =
        @ClosedSemidirect.Triple.U _ _ D.topology (kpOppositeParabolicTriple σ D hn B) := by
  let _ : T2Space F := LocalFieldTopology.t2Space F
  let q := projection σ
  let hq := projection_surjective σ
  let hc := σ.ker_projection_le_center
  let hk := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s := (blockUnipotentSplitting B.reverse n hn q hq hc hk).default
  let sb := (oppositeBlockUnipotentSplitting B n hn hq hc hk).default
  let E := MulAut.conj (B.reverseMatrix F)
  let j : B.reverse.unipotentSubgroup F ≃* B.oppositeUnipotentSubgroup F :=
    (E.subgroupMap (B.reverse.unipotentSubgroup F)).trans
      (MulEquiv.subgroupCongr (B.reverse_unipotentSubgroup_map_conj F))
  have hj (x : B.reverse.unipotentSubgroup F) : (j x).val = E x.val := rfl
  have hwj (x : B.reverse.unipotentSubgroup F) : w * s.val x * w⁻¹ = sb.val (j x) := by
    obtain ⟨y, rfl⟩ := (B.reverse.unipotentSubgroupPowerEquiv n hn).surjective x
    change w * s.val (y ^ n) * w⁻¹ = sb.val (j (y ^ n))
    simp only [map_pow, ← conj_pow]
    apply pow_eq_of_map_eq_of_central_kernel n q hc hk
    calc
      q (w * s.val y * w⁻¹) = B.reverseMatrix F * y.val * (B.reverseMatrix F)⁻¹ := by
        rw [map_mul, map_mul, map_inv, s.property, show q w = B.reverseMatrix F from hw]
      _ = (j y).val := (hj y).symm
      _ = q (sb.val (j y)) := (sb.property (j y)).symm
  change s.val.range.map (MulAut.conj w).toMonoidHom = sb.val.range
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨j y, (hwj y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := j.surjective y
    exact ⟨s.val y, ⟨y, rfl⟩, hwj y⟩

variable (B : BlockShape r) (w : σ.Extension) (hw : projection σ w = B.reverseMatrix F)

include hw in
/-- The lift of block reversal conjugates the reversed upper parabolic onto the
original opposite parabolic. -/
theorem kpParabolic_reversal_conjugation (x : σ.Extension) :
    letI := D.topology
    x ∈ (kpParabolicTriple σ D hn B.reverse).P ↔
      w⁻¹⁻¹ * x * w⁻¹ ∈ (kpOppositeParabolicTriple σ D hn B).P := by
  change projection σ x ∈ B.reverse.parabolic F ↔
    projection σ (w⁻¹⁻¹ * x * w⁻¹) ∈ B.oppositeParabolic F
  simp only [inv_inv, map_mul, map_inv, hw]
  simpa only [MulAut.conj_apply] using
    (B.reverseMatrix_conj_mem_oppositeParabolic_iff F (projection σ x)).symm

include hw in
/-- Membership in the two split radicals corresponds under the same conjugation. -/
theorem kpRadical_reversal_conjugation (x : σ.Extension) :
    letI := D.topology
    x ∈ (kpParabolicTriple σ D hn B.reverse).U ↔
      w⁻¹⁻¹ * x * w⁻¹ ∈ (kpOppositeParabolicTriple σ D hn B).U := by
  let _ : TopologicalSpace σ.Extension := D.topology
  rw [← kpOppositeRadical_eq_map_reverse σ D hn B w hw]
  change x ∈ (kpParabolicTriple σ D hn B.reverse).U ↔
    w⁻¹⁻¹ * x * w⁻¹ ∈ (kpParabolicTriple σ D hn B.reverse).U.map (MulAut.conj w).toMonoidHom
  simp only [inv_inv]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    have heq : y = x := (MulAut.conj w).injective he
    exact heq ▸ hy

omit w hw in
/-- The split standard radical is a limit of compact subgroups. -/
theorem kpParabolic_radical_isLimitOfCompactSubgroups :
    letI := D.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups (kpParabolicTriple σ D hn B).U := by
  obtain ⟨J, rfl⟩ := (BlockShape.leviRootSubsetEquiv r).symm.surjective B
  exact isLimitOfCompactSubgroups_kpStandardUnipotent σ D hn J

include hw in
/-- The split opposite radical is a limit of compact subgroups. -/
theorem kpOppositeParabolic_radical_isLimitOfCompactSubgroups :
    letI := D.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups (kpOppositeParabolicTriple σ D hn B).U := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact isLimitOfCompactSubgroups_of_continuousMulEquiv
    (conjugationEquiv w⁻¹ (kpRadical_reversal_conjugation σ D hn B w hw))
    (kpParabolic_radical_isLimitOfCompactSubgroups σ D hn B.reverse)

end Parabolic

end Langlands.KazhdanPatterson
