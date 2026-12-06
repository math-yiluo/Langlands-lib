import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Representation.FunctionAction

/-! # Maximal compact subgroups adapted to the Harris compact factor -/

noncomputable section

open Algebra NumberField Set Topology
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Langlands.Shimura

section MatrixModel

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "B" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → B)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "G₁" => HarrisUnitaryGroup n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "Gℝ" => HarrisRealGroup n I d

/-- The multiplier of an element of a compact similitude subgroup is one or minus one. -/
theorem harrisCompact_multiplier_eq_one_or_neg_one (L : Subgroup Gℝ)
    (hL : IsCompact (L : Set Gℝ)) {g : Gℝ} (hg : g ∈ L) :
    (σ).multiplier g = 1 ∨ (σ).multiplier g = -1 := by
  have hc : Continuous fun x : Gℝ => |((σ).multiplier x : ℝ)| :=
    (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)).abs
  have habs : |((σ).multiplier g : ℝ)| = 1 :=
    eq_one_of_pos_of_zpow_mem (abs_pos.mpr ((σ).multiplier g).ne_zero) (hL.image hc)
      (fun k => ⟨g ^ k, L.pow_mem hg k, by
        change |((σ).multiplier (g ^ k) : ℝ)| = |((σ).multiplier g : ℝ)| ^ k
        rw [_root_.map_pow, Units.val_pow_eq_pow_val, abs_pow]⟩)
      (fun k => ⟨g⁻¹ ^ k, L.pow_mem (L.inv_mem hg) k, by
        change |((σ).multiplier (g⁻¹ ^ k) : ℝ)| = |((σ).multiplier g : ℝ)|⁻¹ ^ k
        rw [_root_.map_pow, _root_.map_inv, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val, abs_pow, abs_inv]⟩)
  rcases le_total 0 ((σ).multiplier g : ℝ) with h | h
  · left
    exact Units.ext ((abs_of_nonneg h).symm.trans habs)
  · right
    apply Units.ext
    change ((σ).multiplier g : ℝ) = -1
    rwa [abs_of_nonpos h, neg_eq_iff_eq_neg] at habs

/-- The multiplier-one part of a compact overgroup is the compact part of `K_∞`. -/
theorem harrisCompactPart_eq_inf_of_le_compact (L : Subgroup Gℝ)
    (hL : IsCompact (L : Set Gℝ))
    (hle : harrisCompactPart (n := n) (I := I) (d := d) ≤ L) :
    L ⊓ (σ).multiplier.ker = harrisCompactPart (n := n) (I := I) (d := d) := by
  let L₁ : Subgroup G₁ := L.comap (σ).unitaryInclusion
  have hind : Topology.IsInducing (σ).unitaryInclusion := by
    refine Topology.IsInducing.of_comp continuous_unitaryInclusion
      (continuous_fst.comp continuous_subtype_val) ?_
    exact Topology.IsInducing.subtypeVal
  have hrange : range (σ).unitaryInclusion = ((σ).multiplier.ker : Set Gℝ) := by
    ext g
    exact ⟨by rintro ⟨x, rfl⟩; rfl, exists_unitaryInclusion_eq⟩
  have hclosed : IsClosed ((σ).multiplier.ker : Set Gℝ) :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hL₁ : IsCompact (L₁ : Set G₁) := by
    rw [hind.isCompact_iff, Subgroup.coe_comap, image_preimage_eq_inter_range, hrange]
    exact hL.inter_right hclosed
  have hle₁ : Kc ≤ L₁ := fun k hk => hle ⟨hk, rfl⟩
  have heq := harrisUnitaryCompact_maximal L₁ hL₁ hle₁
  refine le_antisymm (fun g hg => ?_) (le_inf hle inf_le_right)
  obtain ⟨g₁, rfl⟩ := exists_unitaryInclusion_eq hg.2
  have hg₁ : g₁ ∈ Kc := heq ▸ (show g₁ ∈ L₁ from hg.1)
  exact ⟨hg₁, rfl⟩

/-- A maximal compact subgroup of the full similitude group has the specified
multiplier-one part for a suitable choice of the subgroup. -/
theorem exists_maximalCompact_harrisCompactPart :
    ∃ K : Subgroup Gℝ, Langlands.CompactIwasawa.IsMaximalCompact K ∧
      K ⊓ (σ).multiplier.ker = harrisCompactPart (n := n) (I := I) (d := d) := by
  classical
  let K₀ := harrisCompactPart (n := n) (I := I) (d := d)
  by_cases hex : ∃ L : Subgroup Gℝ, IsCompact (L : Set Gℝ) ∧ K₀ ≤ L ∧
      ∃ a ∈ L, (σ).multiplier a = -1
  · obtain ⟨L, hL, hle, a, ha, hνa⟩ := hex
    refine ⟨L, ⟨hL, ?_⟩, harrisCompactPart_eq_inf_of_le_compact L hL hle⟩
    intro L' hL' hLL'
    have hker : L' ⊓ (σ).multiplier.ker = K₀ :=
      harrisCompactPart_eq_inf_of_le_compact L' hL' (hle.trans hLL')
    refine le_antisymm (fun g hg => ?_) hLL'
    rcases harrisCompact_multiplier_eq_one_or_neg_one L' hL' hg with hνg | hνg
    · exact hle (hker ▸ (show g ∈ L' ⊓ (σ).multiplier.ker from ⟨hg, hνg⟩))
    · have hga : g * a⁻¹ ∈ L' ⊓ (σ).multiplier.ker := by
        refine ⟨L'.mul_mem hg (L'.inv_mem (hLL' ha)), ?_⟩
        change (σ).multiplier (g * a⁻¹) = 1
        rw [_root_.map_mul, _root_.map_inv, hνg, ← hνa, mul_inv_cancel]
      have hback : g * a⁻¹ * a ∈ L := L.mul_mem (hle (hker ▸ hga)) ha
      rw [_root_.inv_mul_cancel_right] at hback
      exact hback
  · refine ⟨K₀, ⟨isCompact_harrisCompactPart, ?_⟩, inf_eq_left.mpr inf_le_right⟩
    intro L hL hle
    have hν : L ≤ (σ).multiplier.ker := by
      intro g hg
      rcases harrisCompact_multiplier_eq_one_or_neg_one L hL hg with hνg | hνg
      · exact hνg
      · exact (hex ⟨L, hL, hle, g, hg, hνg⟩).elim
    exact (inf_eq_left.mpr hν).symm.trans (harrisCompactPart_eq_inf_of_le_compact L hL hle)

end MatrixModel

namespace KottwitzReal

open AlgebraInvolution

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Places" => E →+* ℝ
local notation "place₀" => C.distinguished
local notation "τ" => harrisArchimedeanInvolution n Places place₀
local notation "e" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "B" => ℝ ⊗[ℚ] A
local notation "K₀" => harrisCompactFactor D C

private local instance : Fintype Places := Fintype.ofFinite Places
private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B

private theorem continuous_realChart : Continuous (e) := by
  have h : Continuous (D.realMatrixEquiv C) :=
    IsModuleTopology.continuous_of_linearMap (D.realMatrixEquiv C).toLinearMap
  exact (((h.units_map _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

private theorem continuous_realChart_symm : Continuous (e).symm := by
  have h : Continuous (D.realMatrixEquiv C).symm :=
    (D.realMatrixEquiv C).symm.toLinearMap.continuous_of_finiteDimensional
  exact (((h.units_map _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

private theorem mem_compactFactor_iff (g : G) : g ∈ K₀ ↔ e g ∈ harrisCompactPart := by
  change (g ∈ D.archimedeanCentralizer C ∧ multiplier σ g = 1) ↔ _
  rw [mem_harrisCompactPart_iff, D.realSimilitudesEquiv_mem_harrisKInfinity C,
    C.realSimilitudesEquiv_multiplier D.totallyRealBasis]
  rfl

/-- A maximal compact subgroup of the full Harris group can be chosen so that its
multiplier-one subgroup and its intersection with the Harris centralizer are both `K₀`. -/
def HarrisFullGroupMaximalCompactStatement : Prop :=
  ∃ K : Subgroup G, Langlands.CompactIwasawa.IsMaximalCompact K ∧
    K ⊓ (multiplier σ).ker = K₀ ∧ K ⊓ D.archimedeanCentralizer C = K₀

theorem harrisFullGroupMaximalCompact : HarrisFullGroupMaximalCompactStatement D C := by
  let chart : G ≃ₜ* HarrisRealGroup n Places place₀ :=
    ⟨e, continuous_realChart D C, continuous_realChart_symm D C⟩
  obtain ⟨L, hL, hLker⟩ :=
    exists_maximalCompact_harrisCompactPart (n := n) (I := Places) (d := place₀)
  let K := L.map chart.symm.toMonoidHom
  have hmem (g : G) : g ∈ K ↔ e g ∈ L := Subgroup.mem_map_equiv
  have hker (g : G) :
      g ∈ (multiplier σ).ker ↔ e g ∈ (τ).multiplier.ker := by
    change multiplier σ g = 1 ↔ (τ).multiplier (e g) = 1
    rw [C.realSimilitudesEquiv_multiplier D.totallyRealBasis]
    rfl
  have hKker : K ⊓ (multiplier σ).ker = K₀ := by
    ext g
    calc
      g ∈ K ⊓ (multiplier σ).ker ↔ e g ∈ L ⊓ (τ).multiplier.ker :=
        and_congr (hmem g) (hker g)
      _ ↔ g ∈ K₀ := hLker.symm ▸ (mem_compactFactor_iff D C g).symm
  have hle : K₀ ≤ K := by
    rw [← hKker]
    exact inf_le_left
  refine ⟨K, hL.map chart.symm, hKker, le_antisymm ?_ (le_inf hle inf_le_left)⟩
  intro g hg
  have hk : e g ∈ harrisKInfinity n Places place₀ :=
    (D.realSimilitudesEquiv_mem_harrisKInfinity C g).mpr hg.2
  have hpos := harrisKInfinity_multiplier_pos n Places place₀
    (Nat.zero_lt_of_lt C.rank_gt_one) ⟨e g, hk⟩
  rcases harrisCompact_multiplier_eq_one_or_neg_one L hL.1 ((hmem g).mp hg.1)
    with hν | hν
  · rw [← hKker]
    exact ⟨hg.1, (hker g).mpr hν⟩
  · change 0 < ((τ).multiplier (e g) : ℝ) at hpos
    simp [hν] at hpos
    linarith

/-- Left finiteness for a compact overgroup restricts to the Harris compact factor. -/
theorem isFiniteVector_harrisCompactFactor_of_le
    {K : Subgroup G} (hK : K₀ ≤ K) {f : G → ℂ}
    (hf : FiniteVectors.IsFiniteVector (Langlands.FunctionAction.functionRepresentation K G) f) :
    FiniteVectors.IsFiniteVector (Langlands.FunctionAction.functionRepresentation K₀ G) f := by
  let ρ := Langlands.FunctionAction.functionRepresentation K G
  let _ : Module.Finite ℂ (FiniteVectors.orbitSpan ρ f) := hf
  apply Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan ρ f)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact FiniteVectors.action_mem_orbitSpan ρ (Subgroup.inclusion hK k) f

end KottwitzReal

end Langlands.Shimura
