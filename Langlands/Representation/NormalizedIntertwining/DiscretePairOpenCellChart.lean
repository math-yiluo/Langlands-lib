import Langlands.Representation.Geometric.PadicReverseOpenOrbitOrdering
import Langlands.Representation.Intertwining.PQCompositionBruhatOrder
import Langlands.Representation.NormalizedIntertwining.UnnormalizedBridge
import Langlands.Representation.NormalizedIntertwining.UnnormalizedQuotientMeasure

/-! # The common Levi chart for block reversal -/

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Geometric Induction PadicField.TopologicalData Aubert.General
open QuotientIntegration (rightTranslate leftQuotient_isOpenQuotientMap)

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {n : ℕ} (B : BlockShape n)

local notation "σ" => (Fin.revPerm : Equiv.Perm (Fin B.length))
local notation "P" => B.parabolic F.Carrier
local notation "U" => B.unipotentSubgroup F.Carrier
local notation "V" => targetRadical F B σ
local notation "w" => weylRepresentative (F := F) B σ
local notation "D" => titsSign F (B.blockPermutation σ⁻¹)

@[simp] theorem permutedShape_revPerm : permutedShape B σ = B.reverse := rfl

private theorem blockPermutation_revPerm_inv :
    B.blockPermutation σ⁻¹ = B.reversePermutation.symm := by
  apply Equiv.ext
  intro x
  obtain ⟨y, rfl⟩ := B.reversePermutation.surjective x
  obtain ⟨⟨i, a⟩, rfl⟩ := B.reverse.indexEquiv.surjective y
  change B.blockPermutation σ⁻¹ (B.reversePermutation (B.reverse.index i a)) =
    B.reversePermutation.symm (B.reversePermutation (B.reverse.index i a))
  rw [Equiv.symm_apply_apply]
  exact (congrArg (B.blockPermutation σ⁻¹) (B.reversePermutation_index i a)).trans
    (B.blockPermutation_index σ⁻¹ i a)

/-- The signed block reversal is the inverse reversal matrix followed by a block diagonal sign. -/
theorem weylRepresentative_revPerm_eq :
    w = (B.reverseMatrix F.Carrier)⁻¹ * D := by
  change permutation n F.Carrier (B.blockPermutation σ⁻¹) * D = _
  rw [blockPermutation_revPerm_inv B]
  exact congrArg (· * D) (map_inv (permutation n F.Carrier) B.reversePermutation)

theorem targetParabolic_revPerm :
    targetParabolic F B σ = B.oppositeParabolic F.Carrier := by
  ext x
  rw [targetParabolic, mem_conjugateSubgroup, inv_inv, permutedShape_revPerm]
  rw [← B.reverseMatrix_conj_mem_oppositeParabolic_iff F.Carrier, weylRepresentative_revPerm_eq]
  have hD : D ∈ B.oppositeParabolic F.Carrier :=
    B.leviSubgroup_le_oppositeParabolic _ (titsSign_mem_leviSubgroup F B _)
  have he : MulAut.conj (B.reverseMatrix F.Carrier)
      ((B.reverseMatrix F.Carrier)⁻¹ * D * x * ((B.reverseMatrix F.Carrier)⁻¹ * D)⁻¹) =
      D * x * D⁻¹ := by
    rw [MulAut.conj_apply]
    group
  rw [he]
  exact ⟨fun hx => by
    have h := mul_mem (mul_mem (inv_mem hD) hx) hD
    simpa [mul_assoc] using h, fun hx => mul_mem (mul_mem hD hx) (inv_mem hD)⟩

theorem targetRadical_revPerm :
    V = B.oppositeUnipotentSubgroup F.Carrier := by
  ext x
  rw [mem_targetRadical_iff, permutedShape_revPerm]
  rw [← B.reverseMatrix_conj_mem_oppositeUnipotentSubgroup_iff F.Carrier,
    weylRepresentative_revPerm_eq]
  have hD := B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup _
    (titsSign_mem_leviSubgroup F B (B.blockPermutation σ⁻¹))
  have he : MulAut.conj (B.reverseMatrix F.Carrier)
      ((B.reverseMatrix F.Carrier)⁻¹ * D * x * ((B.reverseMatrix F.Carrier)⁻¹ * D)⁻¹) =
      D * x * D⁻¹ := by
    rw [MulAut.conj_apply]
    group
  rw [he]
  exact (Subgroup.mem_normalizer_iff.mp hD x).symm

private theorem eq_one_of_mem_source_mem_target {x : GeneralLinear n F.Carrier}
    (hx : x ∈ P) (hy : x ∈ V) : x = 1 := by
  rw [targetRadical_revPerm] at hy
  let c := MulAut.conj (B.reverseMatrix F.Carrier)
  have hP : c (c.symm x) ∈ P := by simpa only [MulEquiv.apply_symm_apply] using hx
  have hV : c (c.symm x) ∈ B.oppositeUnipotentSubgroup F.Carrier := by
    simpa only [MulEquiv.apply_symm_apply] using hy
  apply c.symm.injective
  rw [map_one]
  exact B.reverse.eq_one_of_mem_oppositeParabolic_of_mem_unipotentSubgroup _
    ((B.reverseMatrix_conj_mem_parabolic_iff _ _).mp hP)
    ((B.reverseMatrix_conj_mem_oppositeUnipotentSubgroup_iff _ _).mp hV)

theorem sourceRadical_subgroupOf_reverseTarget_eq_bot :
    (U).subgroupOf V = ⊥ := by
  apply bot_unique
  intro v hv
  exact Subgroup.mem_bot.mpr (Subtype.ext (eq_one_of_mem_source_mem_target F B
    (B.unipotentSubgroup_le_parabolic _ hv) v.property))

private theorem quotientMap_mul_left_of_mem {x : GeneralLinear n F.Carrier}
    (hx : x ∈ P) (y : GeneralLinear n F.Carrier) :
    quotientMap P (x * y) = quotientMap P y :=
  Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_inv_rev, mul_assoc] using (P).inv_mem hx))

section Topology

variable (T : F.TopologicalData)

/-- The geometric orbit with inverse reversal representative is the right translate
of the common Levi radical orbit. -/
theorem cosetOrbit_reverse_eq_rightTranslate :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    cosetOrbit P (B.reverse.parabolic F.Carrier)
        (permutation n F.Carrier (inverseReversalMinimal B).val) =
      (rightTranslate P w⁻¹) '' cosetOrbit P V 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let C := (permutedShape B σ).parabolic F.Carrier
  have hw : w = permutation n F.Carrier (inverseReversalMinimal B).val * D :=
    (weylRepresentative_revPerm_eq F B).trans (congrArg (· * D)
      (map_inv (permutation n F.Carrier) B.reversePermutation).symm)
  have hD : D ∈ P := B.leviSubgroup_le_parabolic _ (titsSign_mem_leviSubgroup F B _)
  have hcoset (c : C) :
      quotientMap P ((permutation n F.Carrier (inverseReversalMinimal B).val)⁻¹ *
          (c : GeneralLinear n F.Carrier)) =
        quotientMap P (w⁻¹ * (c : GeneralLinear n F.Carrier)) := by
    rw [hw, mul_inv_rev, mul_assoc, quotientMap_mul_left_of_mem F B ((P).inv_mem hD)]
  change cosetOrbit P C _ = _
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨m, hm, v, hv, he⟩ := (targetDecomposition F B σ).exists_mul_eq
      ((targetParabolic_conj_iff F B σ _).mp c.property)
    refine ⟨quotientMap P (1⁻¹ * v), ⟨⟨v, hv⟩, rfl⟩, ?_⟩
    change quotientMap P ((1⁻¹ * v) * w⁻¹) =
      quotientMap P ((permutation n F.Carrier (inverseReversalMinimal B).val)⁻¹ * (c : _))
    rw [inv_one, one_mul, hcoset c]
    have hc : w⁻¹ * (c : GeneralLinear n F.Carrier) = m * (v * w⁻¹) := calc
      _ = (w⁻¹ * (c : GeneralLinear n F.Carrier) * w) * w⁻¹ := by group
      _ = (m * v) * w⁻¹ := congrArg (· * w⁻¹) he
      _ = m * (v * w⁻¹) := mul_assoc _ _ _
    rw [hc, quotientMap_mul_left_of_mem F B (B.leviSubgroup_le_parabolic _ hm)]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    let c : C := ⟨w * (v : GeneralLinear n F.Carrier) * w⁻¹,
      (targetParabolic_conj_iff F B σ _).mpr (by
        have he : w⁻¹ * (w * (v : GeneralLinear n F.Carrier) * w⁻¹) * w = v := by group
        rw [he]
        exact (targetDecomposition F B σ).unipotent_le v.property)⟩
    refine ⟨c, ?_⟩
    change quotientMap P ((permutation n F.Carrier (inverseReversalMinimal B).val)⁻¹ * (c : _)) =
      quotientMap P ((1⁻¹ * (v : GeneralLinear n F.Carrier)) * w⁻¹)
    rw [hcoset c]
    change quotientMap P (w⁻¹ * (w * (v : GeneralLinear n F.Carrier) * w⁻¹)) =
      quotientMap P ((1⁻¹ * (v : GeneralLinear n F.Carrier)) * w⁻¹)
    simp [mul_assoc]

/-- The opposite radical orbit of the identity is the open cell in the common Levi model. -/
theorem isOpen_cosetOrbit_reverseTarget :
    letI := T.topology
    IsOpen (cosetOrbit P V 1) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have ho := isOpen_cosetOrbit_inverseReversal T B
  rw [cosetOrbit_reverse_eq_rightTranslate F B T] at ho
  simpa only [Set.preimage_image_eq _ (rightTranslate P w⁻¹).injective] using
    ho.preimage (rightTranslate P w⁻¹).continuous

/-- The quotient by the intersection of radicals maps homeomorphically to
the open orbit in the common Levi model, by a continuous choice of representative. -/
def DiscretePairOpenCellChartStatement : Prop :=
  letI := T.topology
  ∃ (j : LeftQuotient ((U).subgroupOf V) → V)
    (e : LeftQuotient ((U).subgroupOf V) ≃ₜ cosetOrbit P V 1),
    (∀ y, quotientMap ((U).subgroupOf V) (j y) = y) ∧
      (∀ y, (e y).val = quotientMap P (j y : GeneralLinear n F.Carrier))

theorem discretePairOpenCellChart : DiscretePairOpenCellChartStatement F B T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let g := quotientMap ((U).subgroupOf V)
  have hg : IsHomeomorph g := by
    refine ⟨(leftQuotient_isOpenQuotientMap _).continuous,
      (leftQuotient_isOpenQuotientMap _).isOpenMap, ?_, ?_⟩
    · intro x y he
      have h := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
      rw [sourceRadical_subgroupOf_reverseTarget_eq_bot F B, Subgroup.mem_bot] at h
      exact (mul_inv_eq_one.mp h).symm
    · intro y
      exact Quotient.inductionOn y (fun x => ⟨x, rfl⟩)
  let a := hg.homeomorph g
  let b := cosetOrbitMap P V (1 : GeneralLinear n F.Carrier)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F.Carrier n
  let := LocalFieldTopology.generalLinear_sigmaCompactSpace F.Carrier n
  have hV : IsClosed (V : Set (GeneralLinear n F.Carrier)) := by
    rw [targetRadical_revPerm]
    exact B.isClosed_oppositeUnipotentSubgroup _
  have hb : IsHomeomorph b := by
    refine ⟨continuous_cosetOrbitMap P V _,
      isOpenMap_cosetOrbitMap P V _ (B.isClosed_parabolic _) hV
        (isOpen_cosetOrbit_reverseTarget F B T).isLocallyClosed, ?_, ?_⟩
    · intro x y he
      have h := (cosetOrbitMap_eq_iff P V _ x y).mp he
      have hm : (y : GeneralLinear n F.Carrier) * (x : GeneralLinear n F.Carrier)⁻¹ ∈ P := by
        have h' := QuotientGroup.rightRel_apply.mp h
        change (MulAut.conj (1 : GeneralLinear n F.Carrier)⁻¹)
          ((y : GeneralLinear n F.Carrier) * (x : GeneralLinear n F.Carrier)⁻¹) ∈ P at h'
        simpa using h'
      have he := eq_one_of_mem_source_mem_target F B hm
        ((V).mul_mem y.property ((V).inv_mem x.property))
      exact Subtype.ext (mul_inv_eq_one.mp he).symm
    · rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
  exact ⟨a.symm, a.symm.trans (hb.homeomorph b), a.apply_symm_apply, fun y => by
    change quotientMap P (1⁻¹ * (a.symm y : GeneralLinear n F.Carrier)) = _
    rw [inv_one, one_mul]⟩

end Topology

end Langlands.NormalizedIntertwining.Unnormalized
