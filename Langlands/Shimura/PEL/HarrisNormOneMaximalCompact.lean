import Langlands.Shimura.PEL.HarrisArchimedeanCentralizerCompact
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact
import Langlands.Shimura.Unitary.SimilitudeStabilizerChart

/-! # A maximal compact subgroup of the signed Harris norm-one group -/

noncomputable section

open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField _root_.Topology

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "Gm" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "σm" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis

/-- The compact part of `K_∞`, viewed as a subgroup of the signed slice `|ν| = 1`. -/
def harrisNormOneCompact : Subgroup G₁ :=
  (D.archimedeanCentralizer C).comap (G₁).subtype

theorem isCompact_harrisNormOneCompact : IsCompact (harrisNormOneCompact D C : Set G₁) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert isCompact_archimedeanCentralizer_inf_normOne D C using 1
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x.2⟩
  · rintro ⟨hg, hg₁⟩
    exact ⟨⟨g, hg₁⟩, hg, rfl⟩

private theorem continuous_realChart : Continuous (fun g : G => (chart g : Gm)) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  let e := D.realMatrixEquiv C
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  exact Continuous.subtype_mk
    (((he.units_map e.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _

local notation "ν₁" => (multiplier σ).comp (G₁).subtype
local notation "Kc" => harrisNormOneCompact D C

private theorem harrisNormOneCompact_le_ker : Kc ≤ (ν₁).ker :=
  fun g hg => multiplier_eq_one_of_mem D C g.1 hg g.2

/-- A compact overgroup of `K_c` on which the multiplier is one equals `K_c`. -/
theorem harrisNormOneCompact_eq_of_le_ker (L : Subgroup G₁) (hL : IsCompact (L : Set G₁))
    (hKL : Kc ≤ L) (hν : L ≤ (ν₁).ker) : L = Kc := by
  let e : G₁ →* Gm := (chart).toMonoidHom.comp (G₁).subtype
  let j := (σm).unitaryInclusion
  let U := (L.map e).comap j
  have hchart (g : G) : (σm).multiplier (chart g) = multiplier σ g :=
    C.realSimilitudesEquiv_multiplier D.totallyRealBasis g
  have hL' : IsCompact (L.map e : Set Gm) := by
    rw [Subgroup.coe_map]
    exact hL.image ((continuous_realChart D C).comp continuous_subtype_val)
  have hj : IsInducing j := by
    refine IsInducing.of_comp continuous_unitaryInclusion
      (continuous_fst.comp continuous_subtype_val) ?_
    exact IsInducing.subtypeVal
  have hU : IsCompact (U : Set (HarrisUnitaryGroup n (E →+* ℝ) C.distinguished)) := by
    rw [hj.isCompact_iff, Subgroup.coe_comap, Set.image_preimage_eq_of_subset]
    · exact hL'
    · rintro y ⟨g, hg, rfl⟩
      apply exists_unitaryInclusion_eq
      change (σm).multiplier (chart g.1) = 1
      rw [hchart]
      exact hν hg
  have hpart (g : G₁) : g ∈ Kc ↔ e g ∈
      harrisCompactPart (n := n) (I := E →+* ℝ) (d := C.distinguished) := by
    rw [mem_harrisCompactPart_iff]
    change _ ↔ chart g.1 ∈ harrisKInfinity n _ _ ∧ (σm).multiplier (chart g.1) = 1
    rw [D.realSimilitudesEquiv_mem_harrisKInfinity C, hchart]
    exact ⟨fun hg => ⟨hg, harrisNormOneCompact_le_ker D C hg⟩, And.left⟩
  have hKU : harrisUnitaryCompact n (E →+* ℝ) C.distinguished ≤ U := by
    intro k hk
    let g : G := (chart).symm (j k)
    have hg : chart g = j k := (chart).apply_symm_apply _
    have hνg : multiplier σ g = 1 := by
      rw [← hchart g, hg]
      rfl
    let g₁ : G₁ := ⟨g, by
      change (multiplier σ g) ^ 2 = 1
      rw [hνg, one_pow]⟩
    have he : e g₁ = j k := hg
    change j k ∈ L.map e
    refine ⟨g₁, hKL ((hpart g₁).mpr ?_), he⟩
    rw [he, harrisCompactPart_eq_map]
    exact ⟨k, hk, rfl⟩
  have hEq := harrisUnitaryCompact_maximal U hU hKU
  refine le_antisymm (fun g hg => (hpart g).mpr ?_) hKL
  obtain ⟨g', hg'⟩ := exists_unitaryInclusion_eq (g := e g) (by
    change (σm).multiplier (chart g.1) = 1
    rw [hchart]
    exact hν hg)
  have hg'U : g' ∈ U := by
    change j g' ∈ L.map e
    rw [hg']
    exact ⟨g, hg, rfl⟩
  rw [harrisCompactPart_eq_map]
  exact ⟨g', hEq ▸ hg'U, hg'⟩

omit [IsScalarTower E F A] in
private theorem normOne_multiplier_eq_one_or_neg_one (g : G₁) :
    ν₁ g = 1 ∨ ν₁ g = -1 := by
  have hsq : (ν₁ g) ^ 2 = 1 := g.2
  have hsqR : (ν₁ g : ℝ) ^ 2 = 1 := by
    simpa using congrArg (fun r : ℝˣ => (r : ℝ)) hsq
  rcases sq_eq_one_iff.mp hsqR with h | h
  · exact Or.inl (Units.ext (by simpa using h))
  · exact Or.inr (Units.ext (by simpa using h))

/-- The signed norm-one group has a maximal compact subgroup containing `K_c`. -/
theorem exists_harrisNormOneMaximalCompact :
    ∃ K : Subgroup G₁, CompactIwasawa.IsMaximalCompact K ∧ Kc ≤ K := by
  have hKν := harrisNormOneCompact_le_ker D C
  have hclosed : IsClosed ((ν₁).ker : Set G₁) :=
    isClosed_eq ((Points.continuous_multiplier σ ℝ).comp continuous_subtype_val) continuous_const
  by_cases h : ∃ L : Subgroup G₁, IsCompact (L : Set G₁) ∧ Kc < L
  · obtain ⟨L, hL, hKL⟩ := h
    refine ⟨L, ⟨hL, fun M hM hLM => ?_⟩, hKL.le⟩
    have hEq : M ⊓ (ν₁).ker = Kc :=
      harrisNormOneCompact_eq_of_le_ker D C _ (hM.inter_right hclosed)
        (le_inf (hKL.le.trans hLM) hKν) inf_le_right
    have hmem {x : G₁} (hx : x ∈ M) (hνx : ν₁ x = 1) : x ∈ Kc :=
      hEq ▸ (show x ∈ M ⊓ (ν₁).ker from ⟨hx, hνx⟩)
    obtain ⟨g, hg, hgK⟩ : ∃ g, g ∈ L ∧ g ∉ Kc := by
      by_contra! hle
      exact (not_le_of_gt hKL) hle
    have hνg := (normOne_multiplier_eq_one_or_neg_one D g).resolve_left
      (fun h => hgK (hmem (hLM hg) h))
    refine le_antisymm (fun x hx => ?_) hLM
    by_cases hνx : ν₁ x = 1
    · exact hKL.le (hmem hx hνx)
    · have hνx' := (normOne_multiplier_eq_one_or_neg_one D x).resolve_left hνx
      have hνgx : ν₁ (g⁻¹ * x) = 1 := by
        rw [_root_.map_mul, map_inv, hνg, hνx', inv_mul_cancel]
      have hgx := hKL.le (hmem (M.mul_mem (M.inv_mem (hLM hg)) hx) hνgx)
      simpa using L.mul_mem hg hgx
  · refine ⟨Kc, ⟨isCompact_harrisNormOneCompact D C, fun L hL hKL => ?_⟩, le_rfl⟩
    refine le_antisymm ?_ hKL
    by_contra hn
    exact h ⟨L, hL, lt_iff_le_not_ge.mpr ⟨hKL, hn⟩⟩

end Langlands.Shimura.KottwitzReal
