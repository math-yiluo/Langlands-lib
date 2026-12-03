import Langlands.Covering.KazhdanPatterson.KPCuspidalAdmissibility
import Langlands.Covering.KazhdanPatterson.KPInductionContragredient
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentDualSupport
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Group.GL.BlockIwahoriDefinitions

/-! # Smooth duality and order reversal for segment induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape determinant scalar)
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v uA

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Members

variable {A : Type uA} [CommGroup A]
  {G : ∀ s, CentralTwoCocycle (GeneralLinear s F) A}
  {D : ∀ s, LocalSplitData (projection (G s))} {ε : FaithfulCoefficientCharacter A}
  (Δ : KPSegment.{u, uA, v} G D ε)

/-- Admissibility of the base passes to every member by the determinant twist. -/
theorem KPSegment.member_isAdmissible (i : ℕ) :
    letI : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
    Δ.base.obj.IsAdmissible → (Δ.member i).obj.IsAdmissible := by
  let _ : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
  let p := projection (G Δ.rank)
  let s := Δ.exponent * ((Δ.start : ℝ) + i)
  exact (SmoothRep.isAdmissible_twist_iff (kpRealPowerCharacter p s)
    (isOpen_ker_kpRealPowerCharacter p (D Δ.rank).continuous_projection s) Δ.base.obj).mpr

/-- Irreducibility of the base passes to every member by the determinant twist. -/
theorem KPSegment.member_isIrreducible (i : ℕ) :
    letI : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
    Δ.base.obj.IsIrreducible → (Δ.member i).obj.IsIrreducible := by
  let _ : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
  let p := projection (G Δ.rank)
  let s := Δ.exponent * ((Δ.start : ℝ) + i)
  exact (SmoothRep.isIrreducible_twist_iff (kpRealPowerCharacter p s)
    (isOpen_ker_kpRealPowerCharacter p (D Δ.rank).continuous_projection s) Δ.base.obj).mpr

/-- The extra real twist that changes the exponent at one position into the exponent
at another position. -/
def KPSegment.memberTwistIso (i j : ℕ) :
    letI : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
    let p := projection (G Δ.rank)
    let s (k : ℕ) := Δ.exponent * ((Δ.start : ℝ) + k)
    ((kpRealPowerTwist (inl (G Δ.rank)) p (D Δ.rank).continuous_projection
      (projection_inl (G Δ.rank)) ε (s j - s i)).obj (Δ.member i)) ≅ Δ.member j := by
  letI : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
  let p := projection (G Δ.rank)
  let s (k : ℕ) := Δ.exponent * ((Δ.start : ℝ) + k)
  let χ := kpRealPowerCharacter p
  let hχ := isOpen_ker_kpRealPowerCharacter p (D Δ.rank).continuous_projection
  have h : χ (s j - s i) * χ (s i) = χ (s j) := by
    apply MonoidHom.ext
    intro x
    change (realPowerCharacter _ (s j - s i) (p x) * realPowerCharacter _ (s i) (p x)) =
      realPowerCharacter _ (s j) (p x)
    rw [← MonoidHom.mul_apply, ← realPowerCharacter_add, sub_add_cancel]
  apply ObjectProperty.isoMk
  change (Δ.base.obj.twist (χ (s i)) (hχ (s i))).twist (χ (s j - s i)) (hχ _) ≅
    Δ.base.obj.twist (χ (s j)) (hχ (s j))
  simpa only [h] using SmoothRep.twistTwistIso (χ (s j - s i)) (χ (s i)) (hχ _) (hχ _)
    (by rw [h]; exact hχ _) Δ.base.obj

end Members

section Center

variable {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- Real block powers act trivially on the ambient centre when the size-weighted
sum of exponents is zero. -/
theorem coveredLeviBlockRealPowerCharacter_eq_one_onCenter_of_weighted_sum_zero
    (s : Fin B.length → ℝ) (hs : ∑ i, (B.size i : ℝ) * s i = 0)
    (z : Subgroup.center σ.Extension) :
    coveredLeviBlockRealPowerCharacter B σ s ⟨z.val, center_le_leviPreimage B σ z.property⟩ = 1 := by
  have hz : projection σ z.val ∈ Subgroup.center (GeneralLinear r F) :=
    σ.right_mem_center z.property
  obtain ⟨a, ha⟩ := (show projection σ z.val ∈ (Matrix.GeneralLinearGroup.scalar (Fin r)).range by
    rwa [← Matrix.GeneralLinearGroup.center_eq_range_scalar])
  let zL : leviPreimage B σ := ⟨z.val, center_le_leviPreimage B σ z.property⟩
  have hscalar : B.blockScalar F (fun _ => a) = scalar (n := r) a := by
    apply Units.ext
    rw [B.coe_blockScalar, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have heq : coveredLeviBlockProjection B σ zL = fun i => scalar (n := B.size i) a := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection]
    change projection σ z.val = B.blockScalar F (fun _ => a)
    exact ha.symm.trans hscalar.symm
  apply Units.ext
  change (coveredLeviBlockRealPowerCharacter B σ s zL : ℂ) = 1
  rw [coe_coveredLeviBlockRealPowerCharacter, heq]
  let x := LocalField.residueNormalizedAbsoluteValue F (a : F)
  have hx : 0 < x := (LocalField.residueNormalizedAbsoluteValue F).pos (Units.ne_zero a)
  have hdet (i : Fin B.length) :
      LocalField.residueNormalizedAbsoluteValue F (determinant (scalar (n := B.size i) a) : F) =
        x ^ (B.size i : ℝ) := by
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_pow_eq_pow_val, map_pow,
      Real.rpow_natCast]
  simp only [hdet, ← Real.rpow_mul hx.le, ← Real.rpow_sum_of_pos hx, hs,
    Real.rpow_zero, Complex.ofReal_one]

/-- A twist with zero sum of exponents on equal-size blocks leaves the ambient character fixed. -/
theorem coveredLeviBlockRealPowerCharacter_eq_one_onCenter (b : ℕ)
    (hB : ∀ i, B.size i = b) (s : Fin B.length → ℝ) (hs : ∑ i, s i = 0)
    (z : Subgroup.center σ.Extension) :
    coveredLeviBlockRealPowerCharacter B σ s ⟨z.val, center_le_leviPreimage B σ z.property⟩ = 1 := by
  apply coveredLeviBlockRealPowerCharacter_eq_one_onCenter_of_weighted_sum_zero B σ s _ z
  simp only [hB, ← Finset.mul_sum, hs, mul_zero]

end Center

variable {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPSegment.{u, u, v} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

local notation "σ" => (fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))
local notation "B" => Δ.shape
local notation "κ" => (fun i : Fin (BlockShape.length B) => K (BlockShape.size B i))
local notation "Dᵢ" => (fun i : Fin (BlockShape.length B) => D (BlockShape.size B i))
local notation "s₀" => Δ.degree

local notation "SegmentProduct" "[" m "]" =>
  IsGenuineMetaplecticTensorProduct B n (σ s₀) hn (D s₀) ε κ H c m hA Dᵢ Δ.length_pos

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the descending segment tensor exists at an ambient character, so does the ascending
segment tensor at the same character. The real twists relating the two orders sum to zero. -/
theorem KPSegment.exists_ascendingTensor_of_descending
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) (σ s₀)
      (MonoidHom.id (rootsOfUnity n F)) ((B).leviEmbedding F))
    (ω : Subgroup.center (σ s₀).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{v, u} (σ s₀) (D s₀).topology ε B)
    (hτ : SegmentProduct[m] Δ.factorsDown ω τ) :
    ∃ τ' : KPGenuineLeviSmoothRep.{v, u} (σ s₀) (D s₀).topology ε B, SegmentProduct[m] Δ.factors ω τ' := by
  let a (j : Fin (BlockShape.length B)) := Δ.exponent * ((Δ.start : ℝ) + j.val)
  let s (j : Fin (BlockShape.length B)) := a j - a j.rev
  have hrev : (∑ i : Fin (BlockShape.length B), a i.rev) = ∑ i, a i :=
    Equiv.sum_comp Fin.revPerm a
  have hs : ∑ i, s i = 0 := by
    simp only [s, Finset.sum_sub_distrib, hrev, sub_self]
  have hc : (coveredLeviBlockRealPowerCharacter B (σ s₀) s).comp
      (Subgroup.inclusion (center_le_leviPreimage B (σ s₀))) * ω = ω := by
    apply MonoidHom.ext
    intro z
    let zL := (Subgroup.inclusion (center_le_leviPreimage B (σ s₀))) z
    have hz : coveredLeviBlockRealPowerCharacter B (σ s₀) s zL = 1 :=
      coveredLeviBlockRealPowerCharacter_eq_one_onCenter B (σ s₀) Δ.rank (fun _ => rfl) s hs z
    change coveredLeviBlockRealPowerCharacter B (σ s₀) s zL * ω z = ω z
    rw [hz, one_mul]
  let τ' := (coveredLeviBlockRealPowerTwist B (σ s₀) (D s₀) ε s).obj τ
  have hτ' := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B (σ s₀) (D s₀)
    ε n hn κ H c m hA Dᵢ Δ.length_pos Δ.factorsDown s ω τ hτ
  rw [hc] at hτ'
  refine ⟨τ', IsGenuineMetaplecticTensorProduct.of_block_isos B n (σ s₀) hn (D s₀) ε
    κ H c m hA Dᵢ Δ.length_pos ?_ hτ'⟩
  intro j
  change letI := (D Δ.rank).topology
    ((kpRealPowerTwist (inl (σ Δ.rank)) (projection (σ Δ.rank)) (D Δ.rank).continuous_projection
      (projection_inl (σ Δ.rank)) ε (s j)).obj
        (Δ.member (Δ.length - 1 - j.val))) ≅ Δ.member j.val
  have hj : Δ.length - 1 - j.val = j.rev.val := by
    change _ = Δ.length - (j.val + 1)
    omega
  rw [hj]
  exact Δ.memberTwistIso j.rev.val j.val

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ascending induction of admissible segment members is admissible. -/
theorem KPSegment.ascendingInduction_isAdmissible
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) (σ s₀)
      (MonoidHom.id (rootsOfUnity n F)) ((B).leviEmbedding F))
    (ω : Subgroup.center (σ s₀).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{v, u} (σ s₀) (D s₀).topology ε B)
    (hbase : letI : TopologicalSpace (σ Δ.rank).Extension := (D Δ.rank).topology
      Δ.base.obj.IsAdmissible) (hτ : SegmentProduct[m] Δ.factors ω τ) :
    letI : TopologicalSpace (σ s₀).Extension := (D s₀).topology
    ((kpNormalizedInduction (σ s₀) (D s₀) hn ε B).obj τ).obj.IsAdmissible := by
  let _ : TopologicalSpace (σ s₀).Extension := (D s₀).topology
  apply kpNormalizedInduction_isAdmissible
  exact IsGenuineMetaplecticTensorProduct.isAdmissible B n (σ s₀) hn (D s₀)
    ε κ H c m hA Dᵢ Δ.length_pos Δ.factors (fun j => Δ.member_isAdmissible j hbase) hτ

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized ascending product of a segment of admissible irreducible twists dualizes
to the normalized descending product of the dual segment. -/
theorem KPSegment.ascendingInductionContragredient
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) (σ s₀)
      (MonoidHom.id (rootsOfUnity n F)) ((B).leviEmbedding F))
    (ω : Subgroup.center (σ s₀).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{v, u} (σ s₀) (D s₀).topology ε B)
    (hbase : letI : TopologicalSpace (σ Δ.rank).Extension := (D Δ.rank).topology
      Δ.base.obj.IsAdmissible)
    (hibase : letI : TopologicalSpace (σ Δ.rank).Extension := (D Δ.rank).topology
      Δ.base.obj.IsIrreducible)
    (hτ : SegmentProduct[m] Δ.factors ω τ) :
    letI := (D s₀).topology
    letI := (D s₀).isTopologicalGroup
    ∃ τ' : KPGenuineLeviSmoothRep.{v, u} (σ s₀) (D s₀).topology ε.inverse B,
      IsGenuineMetaplecticTensorProduct B n (σ s₀) hn (D s₀) ε.inverse κ H c m hA Dᵢ Δ.length_pos
        Δ.contragredient.factorsDown ω⁻¹ τ' ∧
      Nonempty (((kpNormalizedInduction (σ s₀) (D s₀) hn ε B).obj τ).contragredient ≅
        (kpNormalizedInduction (σ s₀) (D s₀) hn ε.inverse B).obj τ') := by
  let _ : TopologicalSpace (σ s₀).Extension := (D s₀).topology
  let _ : IsTopologicalGroup (σ s₀).Extension := (D s₀).isTopologicalGroup
  have ha (j : Fin (BlockShape.length B)) :
      letI : TopologicalSpace (σ ((B).size j)).Extension := (D ((B).size j)).topology
      (Δ.factors j).obj.IsAdmissible := Δ.member_isAdmissible j hbase
  have hi (j : Fin (BlockShape.length B)) :
      letI : TopologicalSpace (σ ((B).size j)).Extension := (D ((B).size j)).topology
      (Δ.factors j).obj.IsIrreducible := Δ.member_isIrreducible j hibase
  have hdual := IsGenuineMetaplecticTensorProduct.contragredient B n (σ s₀) hn (D s₀)
    ε κ H c m hA Dᵢ Δ.length_pos Δ.factors ha hi hτ
  have hτa := IsGenuineMetaplecticTensorProduct.isAdmissible B n (σ s₀) hn (D s₀)
    ε κ H c m hA Dᵢ Δ.length_pos Δ.factors ha hτ
  refine ⟨τ.contragredient, ?_, ⟨kpNormalizedInductionContragredientIso (σ s₀) (D s₀) hn ε B τ hτa⟩⟩
  exact IsGenuineMetaplecticTensorProduct.of_block_isos B n (σ s₀) hn (D s₀) ε.inverse
    κ H c m hA Dᵢ Δ.length_pos (fun j => Δ.factorsContragredientIso j) hdual

end Langlands.KazhdanPatterson
