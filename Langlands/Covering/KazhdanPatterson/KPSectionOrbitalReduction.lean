import Langlands.Covering.KazhdanPatterson.KPSectionOrbitalLinearity
import Langlands.Covering.KazhdanPatterson.KPSectionCartanPair
import Langlands.Covering.KazhdanPatterson.KPSphericalCartanTransfer
import Langlands.Covering.KazhdanPatterson.KPSphericalOrbitalTransferStatement

/-! # Reduction of spherical orbital transfer to compact Cartan tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Conductor JacquetLanglands KTheory CharZeroLocalField
open Unramified Correspondence
open NormalizedTwoCocycle.Extension (projection sectionMap inl)
attribute [local instance] trivialCoefficientAction

section Linear
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {ϖ : Fˣ}
local notation "G" => GeneralLinear (m+1) F
local notation "K" => GeneralLinearGroup.integralSubgroup (Fin (m+1)) (FML.ringOfIntegers F)

private theorem normalized_cartan_span (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (χ : Fˣ →* ℂˣ) (hu : ∀ z : Fˣ, scalar z ∈ integralSubgroup (FML.ringOfIntegers F) m → χ z = 1)
    {φ : G → ℂ} (hφ : IsSphericalHeckeFunction K scalar χ φ) :
    φ ∈ Submodule.span ℂ {f | ∃ b : SphericalDominantExponents m,
      let a := uniformizerDiagonal ϖ b.val
      IsSphericalCosetFunction K scalar χ (diagonalUnits a) (kpDiagonalHalfModulus F a) f} := by
  let M := linearSphericalModel hϖ χ hu
  have hK : M.κ.range = K := by
    change (integralSubgroup (FML.ringOfIntegers F) m).subtype.range = K
    rw [Subgroup.range_subtype, integralSubgroup_eq_entrywise]
  have hs : φ ∈ sphericalHeckeSubmodule M.κ.range M.ζ M.χ := by
    rw [hK]
    exact hφ
  have hspan : φ ∈ Submodule.span ℂ (Set.range M.normalizedCartanFunction) := by
    rw [← M.span_sphericalCartanFunction
      (fun b => kpDiagonalHalfModulus F ((uniformizerDiagonal ϖ b.val) ^ M.n))
      (fun b => kpDiagonalHalfModulus_ne_zero _)] at hs
    exact hs
  refine Submodule.span_mono ?_ hspan
  rintro _ ⟨b, rfl⟩
  refine ⟨b, ?_⟩
  have ht := M.isSphericalCosetFunction_normalizedCartanFunction b
  rw [hK, show M.n = 1 from rfl, pow_one] at ht
  exact ht

private theorem dominant_uniformizerDiagonal
    (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) (b : SphericalDominantExponents m) :
    Monotone fun i => LocalField.residueNormalizedAbsoluteValue F ((uniformizerDiagonal ϖ b.val) i : F) := by
  intro i j hij
  simp only [uniformizerDiagonal, Units.val_zpow_eq_zpow_val,
    LocalField.residueNormalizedAbsoluteValue_zpow_of_ord_one F (ord_eq_one_of_isUniformizingElement hϖ)]
  have hq : 1 ≤ (LocalField.residueCardinality F : ℝ) :=
    le_of_lt (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  exact zpow_le_zpow_right₀ hq (neg_le_neg (b.property.1 hij))
end Linear

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

private theorem of_padic_fields
    (P : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F], Prop)
    (h : ∀ (p : ℕ) [Fact p.Prime] (E : PadicField.{0} p) [CharZero E.Carrier], P E.Carrier) :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F], P F := by
  have he (p : ℕ) [Fact p.Prime] (E : PadicField.{0} p) [CharZero E.Carrier] (T : E.TopologicalData) :
      letI := T.topology
      letI := T.valuativeRel
      haveI := T.localField
      P E.Carrier := by
    rw [T.eq_of_same_padicField E.canonicalTopologicalData]
    exact h p E
  intro F _ _ _ _ _
  let : CharZero (padicField F).Carrier := inferInstanceAs (CharZero F)
  exact he _ (padicField F) (topologicalData F)

/-- Compact Cartan matching at the normalized representatives, restricted to the
corresponding determinant class. The statement uses no central character. -/
def KPSectionCompactCartanMatchStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : PadicField.{0} p) [CharZero E.Carrier] (n : ℕ) [NeZero n]
    [Fintype (rootsOfUnity n E.Carrier)]
    (hζ : (primitiveRoots n E.Carrier).Nonempty) (hn : (n : E.Carrier) ≠ 0),
    LocalField.residueNormalizedAbsoluteValue E.Carrier (n : E.Carrier) = 1 →
    ∀ (hA : ∀ a : rootsOfUnity n E.Carrier, a ^ n = 1)
      (H : E.Carrierˣ →* E.Carrierˣ →* rootsOfUnity n E.Carrier),
    (H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (m : ℕ), 2 ≤ m+1 → ∀ (c : ℤ)
      (hc : (typeASteinbergProjection (m+1) E.Carrier).ker ≤
        Subgroup.center (TypeASteinbergGroup (m+1) E.Carrier))
      (ψ : (typeASteinbergProjection (m+1) E.Carrier).ker →* rootsOfUnity n E.Carrier),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (hD : IsKPNormalizedIntegralSplitData σ D hn)
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n E.Carrier)) (ϖ : E.Carrierˣ),
    IsUniformizingElement (ValuativeRel.valuation E.Carrier) ϖ → HasKPStandardGenerators E.Carrier m ϖ →
    ∀ (b : SphericalDominantExponents m) (x : GeneralLinear (m+1) E.Carrier),
    letI := D.topology
    let a := uniformizerDiagonal ϖ b.val
    IsRegularSemisimple (x ^ n) → determinant x / determinant (diagonalUnits a) ∈ FML.unitGroup E.Carrier →
    KPHeckeIntegralIdentity σ (kpSectionLinearCartanTest E ϖ b) (kpSectionCoverCartanTest hD ε.val a)
      x (kpTwistedStarMap hn κ H c x)

set_option maxHeartbeats 1400000 in
/-- The compact Cartan identities imply the full fixed-central-character theorem. -/
theorem kpSphericalOrbitalTransfer_of_compact_cartan (h : KPSectionCompactCartanMatchStatement) :
    KPSphericalOrbitalTransferStatement := by
  unfold KPSphericalOrbitalTransferStatement
  refine of_padic_fields _ ?_
  intro p _ E _ n _ hζ hn hn1 hA H hH r hr
  cases r with
  | zero => omega
  | succ m =>
    intro c hc ψ hψ σ D hD ε χt χ hε hunr hχ K Kt Zt t IsBasis IsCoverBasis Hecke IsDominant T hT φ hφ
    let := Fintype.ofFinite (rootsOfUnity n E.Carrier)
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    have hskew (x y : E.Carrierˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
      simp only [MonoidHom.inv_apply, kpHilbertPairing_skew hζ H hH x y, inv_inv, inv_mul_cancel]
    have hκ (a b : Fin (m+1) → E.Carrierˣ) :
        κ (diagonalUnits a, diagonalUnits b) = torusPairing H 0 a b :=
      steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew a b
    have hσ (a b : Fin (m+1) → E.Carrierˣ) :
        σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b := by
      change κ.pointwiseMul (determinantTwist H c) _ = _
      rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply,
        determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
        zpow_zero, mul_one, torusPairing_apply]
      rfl
    have hb : ∀ a, ∃ f, IsCoverBasis a f :=
      (kpSphericalCartanTransfer hD hζ hn1 hA H c hH hσ ε χt χ hε hunr hχ).2.1
    obtain ⟨ϖ, hϖ, hgen⟩ := exists_kpStandardGenerators E.Carrier m
    have hu := kpSphericalLinearCharacter_unramified hD hA χt χ hunr hχ
    have hspan := normalized_cartan_span hϖ χ hu (φ := φ) hφ
    let J := sphericalOpenSubgroup E m
    have hJ : J.toSubgroup = K := integralSubgroup_eq_entrywise _
    have hk := sphericalOpenSubgroup_isCompact E m
    let V := kpSphericalOrbitalSubmodule (κ := κ) (H := H) (c := c) hn (Nat.succ_pos m)
      J hk D (isCompact_kpLiftOpenSubgroup hD) χ χt T
    suffices hmem : φ ∈ V from hmem.2.2
    refine Submodule.span_le.mpr ?_ hspan
    rintro f ⟨b, hf⟩
    let a := uniformizerDiagonal ϖ b.val
    obtain ⟨ft, hft⟩ := hb a
    have he : T f = ft := hT a f ft (fun _ _ hij => dominant_uniformizerDiagonal hϖ b hij) hf hft
    change IsSphericalHeckeFunction J.toSubgroup scalar χ f ∧
      IsSphericalHeckeFunction Kt Zt χt (T f) ∧ KPStarOrbitalMatch hn κ H c f (T f)
    rw [he, hJ]
    refine ⟨IsSphericalCosetFunction.isSphericalHeckeFunction K χ
      (fun _ _ => Matrix.GeneralLinearGroup.scalar_commute _ _) hf,
      IsSphericalCosetFunction.isSphericalHeckeFunction (ζ := Zt) Kt χt
        (fun z g => (Subgroup.mem_center_iff.mp z.property g).symm) hft, ?_⟩
    exact kpStarOrbitalMatch_cartan_of_compact κ H c hζ hH hσ hA hD ε hε hχ J hJ hk a hf hft
      (h p E n hζ hn hn1 hA H hH m hr c hc ψ hψ D hD ε ϖ hϖ hgen b)

end Langlands.KazhdanPatterson
