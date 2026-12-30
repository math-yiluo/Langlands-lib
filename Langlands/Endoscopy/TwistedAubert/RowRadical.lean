import Langlands.Endoscopy.TwistedAubert.RowDirection
import Langlands.Representation.NormalizedIntertwining.UnnormalizedQuotientMeasure
import Langlands.Representation.Geometric.ParabolicOrbitHaarTransport

/-! # Inversion coordinates in the row radical -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.RowAssignment
open GeneralLinear Geometric CuspidalSupport
universe u
variable {n : ℕ} {B C : BlockShape n} (x : RowAssignment B C)
  {K : Type u} [Field K]

/-- The minimal representative has no inversion within a target row. -/
theorem inversion_row {a b : Fin n} (h : IsInversionRoot x.cell.val.val (a,b)) :
    blockIndex C a < blockIndex C b := by
  refine lt_of_le_of_ne (blockIndex_monotone C h.1.le) (fun he => ?_)
  exact lt_asymm ((strictMono_index_iff C _).mp x.cell.val.property.2 _ _ he h.1) h.2

/-- Every inversion root belongs to the coarse radical, even if the row
contains several distinct inducing blocks. -/
theorem inversion_le_radical :
    inversionUnipotent K x.cell.val.val ≤ C.unipotentSubgroup K := by
  intro g hg
  rw [mem_unipotent_iff_blockIndex]
  refine ⟨C.upperTriangularSubgroup_le_parabolic K
    (upperUnipotent_le_upperTriangular n K (inversionUnipotent_le_upperUnipotent _ hg)),?_⟩
  intro a b he
  exact inversionUnipotent_entry_eq hg (fun h => (x.inversion_row h).ne he)

/-- Inside the target radical, membership in the conjugated inducing
parabolic is equivalent to membership in the positive factor. -/
theorem positive_iff (g : GeneralLinear n K) (hg : g ∈ C.unipotentSubgroup K) :
    g ∈ permutationUnipotentPlus n K x.cell.val.val⁻¹ ↔
      g ∈ intersectionSource (C.unipotentSubgroup K) (B.parabolic K)
        (permutation n K x.cell.val.val)⁻¹ := by
  let w := x.cell.val.val
  constructor
  · intro hp
    refine ⟨hg,?_⟩
    have h := (mem_permutationUnipotentPlus_iff n K w⁻¹ g).mp hp |>.2
    rw [map_inv] at h
    exact B.upperTriangularSubgroup_le_parabolic K (upperUnipotent_le_upperTriangular n K h)
  · intro hp
    apply (mem_permutationUnipotentPlus_iff_entries n K w⁻¹ g).mpr
    refine ⟨C.unipotentSubgroup_le_upperUnipotent hg,fun a b hab => ?_⟩
    rcases (blockIndex_monotone B hab.le).eq_or_lt with he | hl
    · have ht : b < a := by
        have hk := (strictMono_index_iff B _).mp x.cell.val.property.1 _ _ he hab
        change w (w⁻¹ b) < w (w⁻¹ a) at hk
        simpa only [Equiv.Perm.inv_def,Equiv.apply_symm_apply] using hk
      exact (C.unipotentSubgroup_le_upperUnipotent hg).1 ht
    · have hP : permutation n K w⁻¹ * g * (permutation n K w⁻¹)⁻¹ ∈ B.parabolic K := by
        rw [map_inv]
        exact hp.2
      have hzero := (mem_parabolic_iff_blockIndex K B _).mp hP _ _ hl
      simpa only [permutation_conjugate_entry,inv_inv,Equiv.Perm.inv_def,
        Equiv.symm_symm,Equiv.apply_symm_apply] using hzero

variable (K) [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]

local notation "N" => C.unipotentSubgroup K
local notation "H" => intersectionSource (C.unipotentSubgroup K) (B.parabolic K)
  (permutation n K x.cell.val.val)⁻¹
local notation "U" => inversionUnipotent K x.cell.val.val

/-- Restrict the positive-times-inversion factorization to the row radical. -/
def radicalChart : (H × U) ≃ₜ N := by
  let w := x.cell.val.val
  let e := (upperUnipotentFactorization K n w⁻¹).choose
  have he := (upperUnipotentFactorization K n w⁻¹).choose_spec
  let j : N → upperUnipotent n K := fun a => ⟨a.val,C.unipotentSubgroup_le_upperUnipotent a.2⟩
  let a : H → permutationUnipotentPlus n K w⁻¹ := fun h =>
    ⟨h.val,(x.positive_iff h.val h.2.1).mpr h.2⟩
  have hmul (g : N) : (e.symm (j g)).1.val * (e.symm (j g)).2.val = g.val := by
    exact (he (e.symm (j g))).symm.trans (congrArg Subtype.val (e.apply_symm_apply (j g)))
  have hfst (g : N) : (e.symm (j g)).1.val ∈ H := by
    have h₁ : (e.symm (j g)).1.val ∈ N := by
      have h₂ := x.inversion_le_radical (e.symm (j g)).2.property
      have ht := (N).mul_mem g.property ((N).inv_mem h₂)
      rw [← hmul g,mul_inv_cancel_right] at ht
      exact ht
    exact (x.positive_iff _ h₁).mp (e.symm (j g)).1.property
  let f : H × U → N := fun z => ⟨z.1.val * z.2.val,
    (N).mul_mem z.1.property.1 (x.inversion_le_radical z.2.property)⟩
  refine { toFun := f
           invFun := fun g => (⟨(e.symm (j g)).1.val,hfst g⟩,(e.symm (j g)).2)
           left_inv := ?_
           right_inv := fun g => Subtype.ext (hmul g)
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · intro z
    have h : j (f z) = e (a z.1,z.2) := Subtype.ext (he (a z.1,z.2)).symm
    have hh := (congrArg e.symm h).trans (e.symm_apply_apply _)
    have h₂ := congrArg Prod.snd hh
    exact Prod.ext (Subtype.ext (congrArg (fun q => q.1.val) hh)) h₂
  · exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  · have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have hc := e.symm.continuous.comp hj
    exact ((continuous_subtype_val.comp hc.fst).subtype_mk _).prodMk hc.snd

theorem radicalChart_val (z : H × U) :
    (x.radicalChart K z).val = z.1.val * z.2.val := rfl

end Langlands.Endoscopy.TwistedAubert.RowAssignment
