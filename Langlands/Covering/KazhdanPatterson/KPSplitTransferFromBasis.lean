import Langlands.Covering.KazhdanPatterson.KPHeckeRadicalSupport
import Langlands.Covering.KazhdanPatterson.KPSphericalCosetSpan
import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralCartanProof
import Langlands.LocalField.NormalizationConsumer

/-! # The split transfer identity from spherical basis coefficients -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear MeasureTheory
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open TwistedVanDijk (unipotentSubgroup_locallyCompact unipotentSubgroup_secondCountable)

attribute [local instance] trivialCoefficientAction
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology unipotentSubgroup_locallyCompact
  unipotentSubgroup_secondCountable glMeasurableSpace glBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

local notation "G" => GeneralLinear r F
local notation "K" => TwistedVanDijk.integralGL F r
local notation "B" => singletons r
local notation "U" => GeneralLinear.BlockShape.unipotentSubgroup B F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

/-- Diagonal tuples ordered by nondecreasing normalized absolute value. -/
def kpDominantDiagonal (b : Fin r → Fˣ) : Prop :=
  Monotone (fun i => absF (b i : F))

private theorem kpDiagonalHalfModulus_ne_zero (a : Fin r → Fˣ) :
    (kpDiagonalHalfModulus F a : ℂ) ≠ 0 := by
  have hpos : 0 < kpDiagonalHalfModulus F a := by
    unfold kpDiagonalHalfModulus
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    split_ifs
    · exact Real.sqrt_pos.2 ((absF).pos_iff.2 (div_ne_zero (a i).ne_zero (a j).ne_zero))
    · exact zero_lt_one
  exact_mod_cast hpos.ne'

/-- The Cartan representatives give the span of the ordinary spherical Hecke functions. -/
theorem mem_span_kpDominantCosetFunctions
    (χ : Fˣ →* ℂˣ) {f : G → ℂ} (hf : IsSphericalHeckeFunction K scalar χ f) :
    f ∈ Submodule.span ℂ {f' | ∃ b : Fin r → Fˣ, kpDominantDiagonal b ∧
      IsSphericalCosetFunction K scalar χ (diagonalUnits b) (kpDiagonalHalfModulus F b) f'} := by
  have hcenter : (scalar (n := r) (R := F)).range ≤ Subgroup.center G := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  let I := {b : Fin r → Fˣ // kpDominantDiagonal b}
  have hrep (g : G) : ∃ b : I, sphericalCosetClass K scalar (diagonalUnits b.val) =
      sphericalCosetClass K scalar g := by
    let π := GroupScheme.SplitTorusValuation.uniformizerUnit F
    obtain ⟨lam, hlam, k₁, hk₁, k₂, hk₂, he⟩ := GeneralLinear.Cartan.exists_cartan
      (BruhatTits.SpecialCompact.uniformizerUnit_isUniformizingElement F) r g
    let b : Fin r → Fˣ := fun i => π ^ lam i
    have hb : kpDominantDiagonal b := by
      intro i j hij
      have hπ : FML.ord F (π : F) = 1 := LocalField.ord_uniformizer F
      simp only [b, Units.val_zpow_eq_zpow_val, LocalField.residueNormalizedAbsoluteValue_zpow_of_ord_one F hπ]
      have hq : 1 ≤ (LocalField.residueCardinality F : ℝ) :=
        le_of_lt (by exact_mod_cast LocalField.residueCardinality_gt_one F)
      exact zpow_le_zpow_right₀ hq (neg_le_neg (hlam hij))
    refine ⟨⟨b, hb⟩, (sphericalCosetClass_eq_iff K scalar hcenter).mpr
      ⟨k₁, TwistedVanDijk.mem_integralGL_of_mem_integralRange hk₁,
        k₂, TwistedVanDijk.mem_integralGL_of_mem_integralRange hk₂, 1, ?_⟩⟩
    simpa [GeneralLinear.Iwasawa.torus, b, π] using he
  have hspan := mem_span_sphericalCosetFunctions K scalar hcenter χ
    (fun b : I => diagonalUnits b.val) (fun b => (kpDiagonalHalfModulus F b.val : ℂ))
    hrep (fun b => kpDiagonalHalfModulus_ne_zero b.val) hf
  refine Submodule.span_mono ?_ hspan
  rintro f' ⟨b, hb⟩
  exact ⟨b.val, b.property, hb⟩

set_option maxHeartbeats 800000 in
/-- Equality of the split constant terms on the dominant spherical basis gives the
split orbital identity for every spherical test function. -/
theorem kpHeckeIntegralIdentity_transfer_of_basisConstantTerms
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
    (D : LocalSplitData (@projection (GeneralLinear r F) (rootsOfUnity n F) _ _ _ σ))
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ)
    (a : Fin r → Fˣ) (ha : JacquetLanglands.IsRegularSemisimple (diagonalUnits a ^ n))
    (δ : σ.Extension) (hδ : projection σ δ = diagonalUnits a ^ n)
    (hC : ∀ c ∈ glCentralizer (diagonalUnits a), Commute (sectionMap σ c) δ)
    (T : (G → ℂ) →ₗ[ℂ] (σ.Extension → ℂ))
    (hExists : ∀ b : Fin r → Fˣ, kpDominantDiagonal b → ∃ ft,
      IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt
        (sectionMap σ (diagonalUnits (b ^ n))) (kpDiagonalHalfModulus F (b ^ n)) ft)
    (hT : ∀ (b : Fin r → Fˣ) f ft, kpDominantDiagonal b →
      IsSphericalCosetFunction K scalar χ (diagonalUnits b) (kpDiagonalHalfModulus F b) f →
      IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt
        (sectionMap σ (diagonalUnits (b ^ n))) (kpDiagonalHalfModulus F (b ^ n)) ft → T f = ft)
    (hCoeff : ∀ (b : Fin r → Fˣ) f ft, kpDominantDiagonal b →
      IsSphericalCosetFunction K scalar χ (diagonalUnits b) (kpDiagonalHalfModulus F b) f →
      IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt
        (sectionMap σ (diagonalUnits (b ^ n))) (kpDiagonalHalfModulus F (b ^ n)) ft →
      kpCoveredSplitConstantTerm σ hn ft a δ = kpSplitConstantTerm f a)
    {φ : G → ℂ} (hφ : IsSphericalHeckeFunction K scalar χ φ) :
    KPHeckeIntegralIdentity σ φ (T φ) (diagonalUnits a) δ := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ := D.isTopologicalGroup
  let μ := orbitalDescentRadicalHaar (E := F) B
  let e (u : U) : G := diagonalUnits a * u.val
  let et (u : U) : σ.Extension := δ * kpBlockRadicalLift σ hn B u
  let P (f : G → ℂ) : Prop :=
    Continuous f ∧ Continuous (T f) ∧
    (∀ k : K, ∀ g, f (k.val⁻¹ * g * k.val) = f g) ∧
    (∀ k : D.base, ∀ g, T f ((D.lift k)⁻¹ * g * D.lift k) = T f g) ∧
    Integrable (f ∘ e) μ ∧ Integrable (T f ∘ et) μ ∧
    kpCoveredSplitConstantTerm σ hn (T f) a δ = kpSplitConstantTerm f a
  have hSpan := mem_span_kpDominantCosetFunctions χ hφ
  have hAll : P φ := by
    refine Submodule.span_induction (p := fun f _ => P f) ?_ ?_ ?_ ?_ hSpan
    · rintro f ⟨b, hb, hf⟩
      obtain ⟨ft, hft⟩ := hExists b hb
      dsimp only [P]
      rw [hT b f ft hb hf hft]
      refine ⟨hf.continuous (TwistedVanDijk.isOpen_integralGL r), hft.continuous hD.compact_open.2,
        ?_, ?_, hf.integrable_radical B μ (diagonalUnits a),
        hft.integrable_coveredRadical B μ σ hn D hD δ, hCoeff b f ft hb hf hft⟩
      · intro k g
        exact hf.biInvariant _ (Subgroup.inv_mem _ k.property) _ k.property g
      · intro k g
        have hk : D.lift k ∈ D.lift.range := ⟨k, rfl⟩
        exact hft.biInvariant _ (D.lift.range.inv_mem hk) _ hk g
    · dsimp only [P]
      simp [kpCoveredSplitConstantTerm, kpSplitConstantTerm]
      exact ⟨continuous_const, continuous_const⟩
    · intro f g _ _ hf hg
      obtain ⟨hc, hct, hK, hKt, hi, hit, hE⟩ := hf
      obtain ⟨hc', hct', hK', hKt', hi', hit', hE'⟩ := hg
      dsimp only [P]
      rw [map_add]
      refine ⟨hc.add hc', hct.add hct', ?_, ?_, hi.add hi', hit.add hit', ?_⟩
      · intro k x
        simp only [Pi.add_apply, hK k x, hK' k x]
      · intro k x
        simp only [Pi.add_apply, hKt k x, hKt' k x]
      · have ho : kpSplitConstantTerm (f + g) a =
            kpSplitConstantTerm f a + kpSplitConstantTerm g a := by
          simp only [kpSplitConstantTerm, Pi.add_apply]
          simp only [Function.comp_def, e, μ] at hi hi'
          rw [integral_add hi hi', mul_add]
        have ht : kpCoveredSplitConstantTerm σ hn (T f + T g) a δ =
            kpCoveredSplitConstantTerm σ hn (T f) a δ +
              kpCoveredSplitConstantTerm σ hn (T g) a δ := by
          simp only [kpCoveredSplitConstantTerm, Pi.add_apply]
          simp only [Function.comp_def, et, μ] at hit hit'
          rw [integral_add hit hit', mul_add]
        rw [ho, ht, hE, hE']
    · intro z f _ hf
      obtain ⟨hc, hct, hK, hKt, hi, hit, hE⟩ := hf
      dsimp only [P]
      rw [map_smul]
      refine ⟨hc.const_smul z, hct.const_smul z, ?_, ?_,
        Integrable.smul z hi, Integrable.smul z hit, ?_⟩
      · intro k x
        simp only [Pi.smul_apply, hK k x]
      · intro k x
        simp only [Pi.smul_apply, hKt k x]
      · have ho : kpSplitConstantTerm (z • f) a = z * kpSplitConstantTerm f a := by
          simp only [kpSplitConstantTerm, Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_left_comm]
        have ht : kpCoveredSplitConstantTerm σ hn (z • T f) a δ =
            z * kpCoveredSplitConstantTerm σ hn (T f) a δ := by
          simp only [kpCoveredSplitConstantTerm, Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_left_comm]
        rw [ho, ht, hE]
  obtain ⟨hc, hct, hK, hKt, _, _, hE⟩ := hAll
  exact (kpHeckeIntegralIdentity_diagonal_iff_constantTerms σ hn D hD a ha δ hδ hC
    φ hc hK (T φ) hct hKt).2 hE

end Langlands.KazhdanPatterson
