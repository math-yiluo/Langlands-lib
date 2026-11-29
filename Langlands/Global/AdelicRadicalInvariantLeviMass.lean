import Langlands.Global.AdelicStandardParabolicIwasawa

/-! # Local `L²` mass of radical-invariant functions in Iwasawa coordinates

For a standard parabolic `P_J = M_J U_J` of a family and a compact subgroup `K` with
`P_J(𝔸) K = G(𝔸)`, `StandardParabolicFamily.exists_lintegral_le_leviMass` bounds the mass of
`|φ|²` on a compact right translate `ι(x) g S` by a constant times
`∫_K ∫_E δ_P(e)⁻¹ |φ(ι(x e) k)|² de dk`, uniformly for continuous `φ` left invariant under
`U_J(𝔸)`, norm-one Levi points `x` and `g` in a compact set. `RadicalInvariantLeviMassStatement`
is the statement form, proved by `radicalInvariantLeviMass`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal CompactlySupported

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "A" => AdelicGroupPoints F G
local notation "A_M" => AdelicGroupPoints F (fam.M J)
local notation "ι" => map F (fam.M J) G (fam.l J ≫ fam.p J)
local notation "ιU" => map F (fam.U J) G (fam.iU J ≫ fam.p J)

/-- The mass of `|φ|²` on a compact right translate of `ι(x) g`, for `φ` left invariant under
`U_J(𝔸)`, a norm-one Levi point `x` and `g` in a compact set, is bounded by a constant times the
Iwasawa mass `∫_K ∫_E δ_P(e)⁻¹ |φ(ι(x e) k)|² de dk` over one compact `E ⊆ M_J(𝔸)`. -/
theorem exists_lintegral_le_leviMass (K : Subgroup A) (hK : IsIwasawaCompact (fam.p J) K)
    {S : Set A} (hS : IsCompact S) {Ω : Set A} (hΩ : IsCompact Ω) :
    ∃ (E : Set A_M) (C : ℝ≥0), IsCompact E ∧
      ∀ φ : A → ℂ, Continuous φ →
        (∀ (u : AdelicGroupPoints F (fam.U J)) (w : A), φ (ιU u * w) = φ w) →
      ∀ x ∈ normOneSubgroup F (fam.M J), ∀ g ∈ Ω,
        ∫⁻ s in S, ‖φ (ι x * g * s)‖ₑ ^ 2 ∂(Measure.haar : Measure A) ≤
          (C : ℝ≥0∞) * ∫⁻ k, ∫⁻ e in E, ((fam.leviModulus J e : ℝ≥0∞))⁻¹ *
            ‖φ (ι (x * e) * (k : A))‖ₑ ^ 2
            ∂(Measure.haar : Measure A_M) ∂(compactHaarProbability F G K hK.isCompact) := by
  obtain ⟨c, -, hconv⟩ := fam.exists_rightConvolution_eq_iwasawa J K hK
  obtain ⟨f, hf1, -, hfc, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hS isClosed_empty (Set.disjoint_empty S)
  let β : C_c(A, ℂ) := ⟨⟨fun z => ((f z : ℝ) : ℂ), Complex.continuous_ofReal.comp f.continuous⟩,
    hfc.comp_left Complex.ofReal_zero⟩
  obtain ⟨E, hE, hEsupp⟩ := fam.exists_compact_radicalKernel_support J β hΩ hK.isCompact
  -- a bound for the radical kernel on the relevant compact set
  have hRc := fam.continuous_radicalKernel J β
  obtain ⟨B, hB⟩ := ((hΩ.prod (hK.isCompact.prod hE)).image hRc.norm).bddAbove
  let R₀ : ℝ≥0 := B.toNNReal
  have hR₀ : ∀ g ∈ Ω, ∀ k ∈ (K : Set A), ∀ m ∈ E,
      ‖fam.radicalKernel J β g k m‖ₑ ≤ (R₀ : ℝ≥0∞) := by
    intro g hg k hk m hm
    have h := hB ⟨(g, k, m), ⟨hg, hk, hm⟩, rfl⟩
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h |>.trans_eq rfl
  have hcr : ∀ r : ℝ, ‖(r : ℂ)‖ₑ = ‖r‖ₑ := fun r => by
    rw [enorm_eq_nnnorm, Complex.nnnorm_real, ← enorm_eq_nnnorm]
  refine ⟨E, c * R₀, hE, fun φ hφ hφU x hx g hg => ?_⟩
  let ψ : A → ℂ := fun z => ((‖φ z‖ ^ 2 : ℝ) : ℂ)
  have hψ : Continuous ψ := Complex.continuous_ofReal.comp ((continuous_norm.comp hφ).pow 2)
  have hψU : ∀ (u : AdelicGroupPoints F (fam.U J)) (w : A), ψ (ιU u * w) = ψ w := by
    intro u w
    simp only [ψ, hφU]
  have h := hconv β ψ hψ hψU x hx g
  set y : A := ι x * g with hy
  -- the left side is the convolution
  have hint : Integrable (fun s : A => β s * ψ (y * s)) (Measure.haar : Measure A) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact β.continuous.mul (hψ.comp (continuous_const.mul continuous_id))
    · exact β.hasCompactSupport.mul_right
  have hreal : ∀ s : A, β s * ψ (y * s) = ((f s * ‖φ (y * s)‖ ^ 2 : ℝ) : ℂ) := by
    intro s
    simp only [β, ψ, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
      Complex.ofReal_mul]
  have hnn : ∀ s : A, 0 ≤ f s * ‖φ (y * s)‖ ^ 2 := fun s =>
    mul_nonneg (hf01 s).1 (sq_nonneg _)
  have hintR : Integrable (fun s : A => f s * ‖φ (y * s)‖ ^ 2) (Measure.haar : Measure A) := by
    have := hint.norm
    refine this.congr (Filter.Eventually.of_forall fun s => ?_)
    change ‖β s * ψ (y * s)‖ = f s * ‖φ (y * s)‖ ^ 2
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (hnn s)]
  have hL : ∫⁻ s in S, ‖φ (y * s)‖ₑ ^ 2 ∂(Measure.haar : Measure A) ≤
      ‖AdelicGroupPoints.rightConvolution F G β ψ y‖ₑ := by
    unfold AdelicGroupPoints.rightConvolution
    rw [integral_congr_ae (Filter.Eventually.of_forall hreal), integral_complex_ofReal,
      hcr, Real.enorm_eq_ofReal (integral_nonneg hnn),
      ofReal_integral_eq_lintegral_ofReal hintR (Filter.Eventually.of_forall hnn)]
    calc ∫⁻ s in S, ‖φ (y * s)‖ₑ ^ 2 ∂(Measure.haar : Measure A)
        = ∫⁻ s in S, ENNReal.ofReal (f s * ‖φ (y * s)‖ ^ 2) ∂(Measure.haar : Measure A) := by
          refine setLIntegral_congr_fun hS.measurableSet (fun s hs => ?_)
          rw [hf1 hs, Pi.one_apply, one_mul, ENNReal.ofReal_pow (norm_nonneg _),
            ofReal_norm]
      _ ≤ ∫⁻ s, ENNReal.ofReal (f s * ‖φ (y * s)‖ ^ 2) ∂(Measure.haar : Measure A) :=
          setLIntegral_le_lintegral _ _
  -- the right side of the Iwasawa identity
  have hpt : ∀ (k : K) (m : A_M),
      ‖((fam.leviModulus J m : ℝ))⁻¹ • (fam.radicalKernel J β g k (x⁻¹ * m) * ψ (ι m * (k : A)))‖ₑ ≤
        (R₀ : ℝ≥0∞) * E.indicator (fun e => ((fam.leviModulus J e : ℝ≥0∞))⁻¹ *
          ‖φ (ι (x * e) * (k : A))‖ₑ ^ 2) (x⁻¹ * m) := by
    intro k m
    by_cases hm : x⁻¹ * m ∈ E
    · rw [Set.indicator_of_mem hm, mul_inv_cancel_left]
      have hδ : fam.leviModulus J m = fam.leviModulus J (x⁻¹ * m) := by
        rw [← fam.leviModulus_mul_normOne J hx (x⁻¹ * m), mul_inv_cancel_left]
      rw [enorm_smul, enorm_mul, hδ]
      have h1 : ‖((fam.leviModulus J (x⁻¹ * m) : ℝ))⁻¹‖ₑ =
          ((fam.leviModulus J (x⁻¹ * m) : ℝ≥0∞))⁻¹ := by
        rw [← NNReal.coe_inv, enorm_eq_nnnorm, NNReal.nnnorm_eq, ENNReal.coe_inv
          (fam.leviModulus_pos J _).ne']
      have h2 : ‖ψ (ι m * (k : A))‖ₑ = ‖φ (ι m * (k : A))‖ₑ ^ 2 := by
        change ‖((‖φ (ι m * (k : A))‖ ^ 2 : ℝ) : ℂ)‖ₑ = _
        rw [hcr, Real.enorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm]
      rw [h1, h2]
      calc ((fam.leviModulus J (x⁻¹ * m) : ℝ≥0∞))⁻¹ *
            (‖fam.radicalKernel J β g k (x⁻¹ * m)‖ₑ * ‖φ (ι m * (k : A))‖ₑ ^ 2)
          ≤ ((fam.leviModulus J (x⁻¹ * m) : ℝ≥0∞))⁻¹ *
            ((R₀ : ℝ≥0∞) * ‖φ (ι m * (k : A))‖ₑ ^ 2) := by
            gcongr
            exact hR₀ g hg k k.property _ hm
        _ = _ := by ring
    · have h0 : fam.radicalKernel J β g k (x⁻¹ * m) = 0 := by
        by_contra hne
        exact hm (hEsupp g hg k k.property _ hne)
      rw [h0, zero_mul, smul_zero, enorm_zero]
      exact bot_le
  calc ∫⁻ s in S, ‖φ (ι x * g * s)‖ₑ ^ 2 ∂(Measure.haar : Measure A)
      ≤ ‖AdelicGroupPoints.rightConvolution F G β ψ y‖ₑ := hL
    _ = ‖(c : ℝ) • ∫ k, ∫ m, ((fam.leviModulus J m : ℝ))⁻¹ •
          (fam.radicalKernel J β g k (x⁻¹ * m) * ψ (ι m * (k : A)))
          ∂(Measure.haar : Measure A_M) ∂(compactHaarProbability F G K hK.isCompact)‖ₑ := by
        rw [hy, h]
    _ ≤ (c : ℝ≥0∞) * ∫⁻ k, ∫⁻ m, ‖((fam.leviModulus J m : ℝ))⁻¹ •
          (fam.radicalKernel J β g k (x⁻¹ * m) * ψ (ι m * (k : A)))‖ₑ
          ∂(Measure.haar : Measure A_M) ∂(compactHaarProbability F G K hK.isCompact) := by
        rw [enorm_smul]
        have hc : ‖(c : ℝ)‖ₑ = (c : ℝ≥0∞) := by
          rw [enorm_eq_nnnorm, NNReal.nnnorm_eq]
        rw [hc]
        gcongr
        refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun k => ?_)
        exact enorm_integral_le_lintegral_enorm _
    _ ≤ (c : ℝ≥0∞) * ∫⁻ k, ∫⁻ m, (R₀ : ℝ≥0∞) * E.indicator (fun e =>
          ((fam.leviModulus J e : ℝ≥0∞))⁻¹ * ‖φ (ι (x * e) * (k : A))‖ₑ ^ 2) (x⁻¹ * m)
          ∂(Measure.haar : Measure A_M) ∂(compactHaarProbability F G K hK.isCompact) := by
        gcongr with k m
        exact hpt k m
    _ = (c : ℝ≥0∞) * ∫⁻ k, (R₀ : ℝ≥0∞) * ∫⁻ e in E,
          ((fam.leviModulus J e : ℝ≥0∞))⁻¹ * ‖φ (ι (x * e) * (k : A))‖ₑ ^ 2
          ∂(Measure.haar : Measure A_M) ∂(compactHaarProbability F G K hK.isCompact) := by
        congr 1
        refine lintegral_congr fun k => ?_
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_mul_left_eq_self (fun m => E.indicator (fun e =>
            ((fam.leviModulus J e : ℝ≥0∞))⁻¹ * ‖φ (ι (x * e) * (k : A))‖ₑ ^ 2) m) x⁻¹,
          lintegral_indicator hE.measurableSet]
    _ = ((c * R₀ : ℝ≥0) : ℝ≥0∞) * ∫⁻ k, ∫⁻ e in E,
          ((fam.leviModulus J e : ℝ≥0∞))⁻¹ * ‖φ (ι (x * e) * (k : A))‖ₑ ^ 2
          ∂(Measure.haar : Measure A_M) ∂(compactHaarProbability F G K hK.isCompact) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul, mul_assoc]

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints

/-- **Local `L²` mass in Iwasawa coordinates.** For a compatible standard parabolic family of a
group over a number field, a standard index `J`, a compact subgroup `K` with
`P_J(𝔸) K = G(𝔸)` and compact sets `S, Ω ⊆ G(𝔸)`, there are a compact `E ⊆ M_J(𝔸)` and
`C ≥ 0` such that for every continuous `φ : G(𝔸) → ℂ` left invariant under `U_J(𝔸)`, every
`x ∈ M_J(𝔸)¹` and every `g ∈ Ω`,
`∫_S |φ(ι(x) g s)|² ds ≤ C ∫_K ∫_E δ_P(e)⁻¹ |φ(ι(x e) k)|² de dk`,
with Mathlib's Haar measures on `G(𝔸)` and `M_J(𝔸)`, the Haar probability on `K`,
`ι = map F M_J G (l ≫ p)` and `δ_P = leviModulus`. -/
def RadicalInvariantLeviMassStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p J) K)
    (S Ω : Set (AdelicGroupPoints F G)), IsCompact S → IsCompact Ω →
    ∃ (E : Set (AdelicGroupPoints F (fam.M J))) (C : ℝ≥0), IsCompact E ∧
      ∀ φ : AdelicGroupPoints F G → ℂ, Continuous φ →
        (∀ (u : AdelicGroupPoints F (fam.U J)) (w : AdelicGroupPoints F G),
          φ (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * w) = φ w) →
      ∀ x ∈ normOneSubgroup F (fam.M J), ∀ g ∈ Ω,
        ∫⁻ s in S, ‖φ (map F (fam.M J) G (fam.l J ≫ fam.p J) x * g * s)‖ₑ ^ 2
            ∂(Measure.haar : Measure (AdelicGroupPoints F G)) ≤
          (C : ℝ≥0∞) * ∫⁻ k, ∫⁻ e in E, ((fam.leviModulus J e : ℝ≥0∞))⁻¹ *
            ‖φ (map F (fam.M J) G (fam.l J ≫ fam.p J) (x * e) * (k : AdelicGroupPoints F G))‖ₑ ^ 2
            ∂(Measure.haar : Measure (AdelicGroupPoints F (fam.M J)))
            ∂(compactHaarProbability F G K hK.isCompact)

theorem radicalInvariantLeviMass : RadicalInvariantLeviMassStatement := by
  intro F _ _ G _ _ _ fam J K hK S Ω hS hΩ
  exact fam.exists_lintegral_le_leviMass J K hK hS hΩ

end Langlands.Global
