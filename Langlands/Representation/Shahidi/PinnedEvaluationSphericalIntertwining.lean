import Langlands.BaseChange.SphericalSeparation
import Langlands.BaseChange.UnramifiedWeylJacquetSupport.Characters
import Langlands.Representation.Induction.RankCast
import Langlands.Representation.RankinSelberg.HighlyRamified.ShellExpansion
import Langlands.Representation.Shahidi.BlockSwapSphericalLevi
import Langlands.Representation.Shahidi.BlockSwapSphericalPrincipalSeries
import Langlands.Representation.Shahidi.IntertwiningPadicFunctional
import Langlands.Representation.Shahidi.PinnedEvaluationSphericalJacquet
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Unramified.SphericalGenerationReduction

/-! # The unramified block-swap scalar -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open Conductor.UnramifiedPrincipalSeries Correspondence GeneralLinear HarmonicAnalysis
  MeasureTheory NormalizedIntertwining RankinSelberg Unramified Unramified.SphericalExistence
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T₀" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T₀).topology
private local instance : ValuativeRel F.Carrier := (T₀).valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
private local instance : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩
private local instance (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
  (T₀).generalLinearTopologicalGroup d

local notation "ϖ₀" => Unramified.uniformizerUnit_isUniformizingElement F
local notation "q₀" => PadicField.TopologicalData.residueCardinality T₀

private theorem sum_root_differences (n : ℕ) (ν : Fin n → ℤ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (ν i - ν j)) =
      ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * ν i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos (j : Fin n) : (0 : Fin (n + 1)) < j.succ := Nat.zero_lt_succ j.val
    simp only [Finset.sum_filter] at ih
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.not_lt_zero, ite_false,
      hpos, ite_true, Fin.succ_lt_succ_iff, zero_add]
    rw [ih (fun i => ν i.succ)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, Fin.val_zero, Fin.val_succ]
    rw [sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring

private theorem ord_eq_canonical (a : F.Carrierˣ) : ord ϖ₀ a = (T₀).ord (a : F.Carrier) := by
  have hv := valuation_eq_pow_ord ϖ₀ a
  rw [← map_zpow₀] at hv
  have h := congrArg (fun v =>
    -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F.Carrier v)) hv
  change (T₀).ord (a : F.Carrier) =
    (T₀).ord (((T₀).uniformizerUnit : F.Carrier) ^ ord ϖ₀ a) at h
  rw [(T₀).ord_zpow,
    show (T₀).ord ((T₀).uniformizerUnit : F.Carrier) = 1 from (T₀).ord_uniformizer, mul_one] at h
  exact h.symm

private theorem sphericalPrincipalSeriesSection_eq_value {r : ℕ}
    (z : Fin (r + 1) → ℂˣ) (g : GeneralLinear (r + 1) F.Carrier) :
    BaseChange.sphericalPrincipalSeriesSection F z g =
      value ϖ₀ r (sphericalSection ϖ₀ r (show IsResidueCardinality (F := F.Carrier) q₀ from rfl) z) g := by
  obtain ⟨b, hb, k, hk, rfl⟩ :=
    GeneralLinear.Iwasawa.exists_upperTriangular_mul (ValuativeRel.valuation F.Carrier) g
  let B : Borel (F := F.Carrier) r := ⟨b, hb⟩
  let ν : Fin (r + 1) → ℤ := fun i => (T₀).ord (b.val i i)
  have hν (i : Fin (r + 1)) : ord ϖ₀ (diagonalUnit r i B) = ν i :=
    ord_eq_canonical F (diagonalUnit r i B)
  rw [BaseChange.sphericalPrincipalSeriesSection_rightInvariant F z _ ⟨k, hk⟩,
    BaseChange.sphericalPrincipalSeriesSection_of_isUpperTriangular F r z b hb ν (fun _ => rfl),
    sphericalSection_borel_mul_integral ϖ₀ r _ z B hk, normalizedCharacter_apply,
    halfModulusCharacter_apply, BaseChange.regularElementaryRho, sum_root_differences]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hν]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change (z i : ℂ) ^ ν i = (↑(z i ^ ord ϖ₀ (diagonalUnit r i B)) : ℂ)
  rw [Units.val_zpow_eq_zpow_val, hν i]

private abbrev PrincipalCarrier {r : ℕ} (z : Fin (r + 1) → ℂˣ) :=
  Induction.SmoothFunctions ((borelShape r).parabolic F.Carrier) (borelInducing F z)

local notation "PS" => PrincipalCarrier F

private def principalEvalOne {r : ℕ} (z : Fin (r + 1) → ℂˣ) : PS z →ₗ[ℂ] ℂ :=
  (PiTensorProduct.constantBaseRingEquiv (Fin (borelShape r).length) ℂ).toLinearMap.comp
    (evalAt F z 1)

private theorem principalEvalOne_translate {r : ℕ} (z : Fin (r + 1) → ℂˣ) (v : PS z)
    (hv : ∀ k ∈ sphericalSubgroup F r, principalSeriesOfTuple F z k v = v)
    (g : GeneralLinear (r + 1) F.Carrier) :
    principalEvalOne F z (principalSeriesOfTuple F z g v) =
      BaseChange.sphericalPrincipalSeriesSection F z g * principalEvalOne F z v := by
  obtain ⟨b, k, hk, rfl⟩ := exists_borel_mul_spherical F g
  rw [BaseChange.sphericalPrincipalSeriesSection_rightInvariant F z _ ⟨k, hk⟩,
    BaseChange.sphericalPrincipalSeriesSection_borel, map_mul, Module.End.mul_apply, hv k hk]
  unfold principalEvalOne
  simp only [LinearMap.comp_apply, evalAt_apply, eval_principalSeriesOfTuple, one_mul]
  have h := (T₀).normalizedProductInduced_covariant (borelShape r) (blockCharacters F z) v b 1
  rw [mul_one, BaseChange.WeylJacquet.blockTensor_eq_smul] at h
  let m := (borelShape r).leviProjection F.Carrier b
  have hχ : (BaseChange.WeylJacquet.borelCharacter F z m : ℂ) =
      ∏ i : Fin (r + 1), (Unramified.character F (z i) (determinant (m i)) : ℂ) := by
    change (↑(∏ i : Fin (r + 1), Unramified.character F (z i) (determinant (m i))) : ℂ) = _
    simp only [Units.coe_prod]
  rw [h, map_smul, map_smul, hχ]
  exact (mul_assoc _ _ _).symm

/-- Identity evaluation on the spherical line detects a fixed vector and, after
normalization, gives the scalar spherical section on its translates. -/
theorem exists_sphericalPrincipalSeriesTest {r : ℕ} (z : Fin (r + 1) → ℂˣ) (v : PS z)
    (hv : ∀ k ∈ maximalCompact T₀ (r + 1), principalSeriesOfTuple F z k v = v) (hv₀ : v ≠ 0) :
    ∃ ℓ : PS z →ₗ[ℂ] ℂ, ℓ v = 1 ∧
      (∀ w : PS z, (∀ k ∈ maximalCompact T₀ (r + 1), principalSeriesOfTuple F z k w = w) →
        w = ℓ w • v) ∧
      ∀ g, ℓ (principalSeriesOfTuple F z g v) =
        value ϖ₀ r (sphericalSection ϖ₀ r (show IsResidueCardinality (F := F.Carrier) q₀ from rfl) z) g := by
  let K := sphericalSubgroup F r
  have hk (k : GeneralLinear (r + 1) F.Carrier) (h : k ∈ K) : k ∈ maximalCompact T₀ (r + 1) :=
    (GeneralLinearGroup.mem_integralSubgroup _ _ k).mpr ((Conductor.mem_integralSubgroup _ _ k).mp h)
  let v' : fixedVectors (principalSeriesOfTuple F z) K := ⟨v, fun k => hv k (hk k k.property)⟩
  have he := SphericalGeneration.scalarEvaluation_injective F z
  have hz : principalEvalOne F z v ≠ 0 := by
    intro h
    apply hv₀
    have h' : SphericalGeneration.scalarEvaluation F z v' = SphericalGeneration.scalarEvaluation F z 0 :=
      h.trans (map_zero _).symm
    exact congrArg Subtype.val (he h')
  let ℓ := (principalEvalOne F z v)⁻¹ • principalEvalOne F z
  have hℓ : ℓ v = 1 := inv_mul_cancel₀ hz
  refine ⟨ℓ, hℓ, ?_, ?_⟩
  · intro w hw
    let w' : fixedVectors (principalSeriesOfTuple F z) K := ⟨w, fun k => hw k (hk k k.property)⟩
    have h : w' = ℓ w • v' := by
      apply he
      simp only [map_smul]
      change principalEvalOne F z w =
        ((principalEvalOne F z v)⁻¹ * principalEvalOne F z w) * principalEvalOne F z v
      rw [mul_comm _ (principalEvalOne F z w), mul_assoc, inv_mul_cancel₀ hz, mul_one]
    exact congrArg Subtype.val h
  · intro g
    change (principalEvalOne F z v)⁻¹ * principalEvalOne F z (principalSeriesOfTuple F z g v) = _
    rw [principalEvalOne_translate F z v (fun k h => hv k (hk k h)),
      mul_comm (BaseChange.sphericalPrincipalSeriesSection F z g), ← mul_assoc,
      inv_mul_cancel₀ hz, one_mul, sphericalPrincipalSeriesSection_eq_value]

section BlockSwap

open GeneralLinear.ComplexSpherical

variable {m n : ℕ}

local notation "source" => PadicField.TopologicalData.ShahidiSourceSpace T₀ (Nat.succ_pos m) (Nat.succ_pos n)
local notation "eval" => PadicField.TopologicalData.shahidiSourceEval T₀ (Nat.succ_pos m) (Nat.succ_pos n)
local notation "fieldFunction" =>
  PadicField.TopologicalData.shahidiSourceFunction T₀ (Nat.succ_pos m) (Nat.succ_pos n)

private theorem upper_mem_blockSwapRadical (X : Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier) :
    upper (m + 1) (n + 1) F.Carrier X ∈ (UnramifiedSection.shape m n).unipotentSubgroup F.Carrier := by
  let hm := Nat.succ_pos m
  let hn := Nat.succ_pos n
  rw [UnramifiedSection.shape, BlockShape.mem_unipotentSubgroup_iff, twoBlocks_mem_parabolic_iff]
  refine ⟨upper_second_first _ _ _ X, ?_⟩
  intro i
  fin_cases i
  · intro a b
    exact (congrArg₂ (upper _ _ _ X).val (twoBlocks_index_first hm hn a)
      (twoBlocks_index_first hm hn b)).trans (upper_first_first _ _ _ X a b)
  · intro a b
    exact (congrArg₂ (upper _ _ _ X).val (twoBlocks_index_second hm hn a)
      (twoBlocks_index_second hm hn b)).trans (upper_second_second _ _ _ X a b)

private def shiftedTrivialTuple (m n : ℕ) (s : ℂ) : Fin ((m + 1) + (n + 1)) → ℂˣ :=
  Fin.append (fun _ => 1 * spectralShiftUnit q₀ (T₀).residueCardinality_gt_one s) (fun _ => 1)

private theorem pairEval_blockSwap_eq {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
    (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
    (s : ℂ) (f : source s π₁ π₂) (v₁ : V₁) (v₂ : V₂)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (hf : eval s π₁ π₂ f 1 = pairTensor v₁ v₂)
    (hfix : ∀ g k, k ∈ maximalCompact T₀ (m + 1 + (n + 1)) →
      eval s π₁ π₂ f (g * k) = eval s π₁ π₂ f g)
    (h₁ : ∀ g, ℓ₁ (π₁ g v₁) =
      value ϖ₀ m (sphericalSection ϖ₀ m (show IsResidueCardinality (F := F.Carrier) q₀ from rfl)
        (fun _ => 1)) g)
    (h₂ : ∀ g, ℓ₂ (π₂ g v₂) =
      value ϖ₀ n (sphericalSection ϖ₀ n (show IsResidueCardinality (F := F.Carrier) q₀ from rfl)
        (fun _ => 1)) g)
    (Y : Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier) :
    pairFunctional ℓ₁ ℓ₂ (intertwiningIntegrand (m + 1) (n + 1) 1 (fieldFunction s π₁ π₂ f) Y) =
      blockSwapSphericalSection ϖ₀ (show IsResidueCardinality (F := F.Carrier) q₀ from rfl)
        (shiftedTrivialTuple F m n s) Y := by
  let g := blockWeyl (m + 1) (n + 1) F.Carrier *
    intertwiningUnipotent (m + 1) (n + 1) F.Carrier Y
  have hg₁ : (T₀).determinantNorm _ g = 1 :=
    OpenCell.determinantNorm_blockWeyl_mul_intertwiningUnipotent ϖ₀ Y
  obtain ⟨X, g₁, g₂, k, hk, hg⟩ :=
    OpenCell.exists_eq_upper_mul_blockSum_mul (r := m) (t := n) ϖ₀ g
  have hk' : k ∈ maximalCompact T₀ (m + 1 + (n + 1)) :=
    (GeneralLinearGroup.mem_integralSubgroup _ _ k).mpr ((Conductor.mem_integralSubgroup _ _ k).mp hk)
  rw [hg] at hg₁
  change pairFunctional ℓ₁ ℓ₂ (eval s π₁ π₂ f (g * 1)) =
    value ϖ₀ (m + 1 + n) (sphericalSection ϖ₀ (m + 1 + n) _
      (shiftedTrivialTuple F m n s)) g
  rw [mul_one, hg, sphericalShahidiSource_apply_balanced F π₁ π₂ s f v₁ v₂ hf hfix X g₁ g₂ k hk' hg₁,
    map_smul, pairFunctional_pairTensor, h₁, h₂]
  rw [shiftedTrivialTuple, shiftedSphericalSection_eq_leviValue F ϖ₀ _ _ s
    (upper_mem_blockSwapRadical F X) hk g₁ g₂ hg₁]
  exact (mul_assoc _ _ _).symm

private theorem shiftedTrivialTuple_ratio (s : ℂ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    ((shiftedTrivialTuple F m n s (i.castAdd (n + 1)) /
      shiftedTrivialTuple F m n s (j.natAdd (m + 1)) : ℂˣ) : ℂ) = spectralPoint q₀ s := by
  simp only [shiftedTrivialTuple, Fin.append_left, Fin.append_right, one_mul, div_one, coe_spectralShiftUnit]

private theorem integral_blockSwapTrivialTuple {s : ℂ} (hs : 0 < s.re) :
    let S := blockSwapSphericalSection ϖ₀ (show IsResidueCardinality (F := F.Carrier) q₀ from rfl)
      (shiftedTrivialTuple F m n s)
    Integrable S (OpenCell.matrixHaar F (n + 1) (m + 1)) ∧
      (∫ Y, S Y ∂OpenCell.matrixHaar F (n + 1) (m + 1)) =
        ((1 - spectralPoint q₀ (1 + s)) / (1 - spectralPoint q₀ s)) ^ ((m + 1) * (n + 1)) := by
  let hq : IsResidueCardinality (F := F.Carrier) q₀ := rfl
  have ho : FML.ord F.Carrier ((T₀).uniformizerUnit : F.Carrier) = 1 := by
    rw [FML.ord_of_ne_zero F.Carrier (T₀).uniformizerUnit.ne_zero]
    change ((T₀).ord ((T₀).uniformizerUnit : F.Carrier) : WithTop ℤ) = 1
    rw [show (T₀).ord ((T₀).uniformizerUnit : F.Carrier) = 1 from (T₀).ord_uniformizer]
    rfl
  have hnorm (i : Fin (m + 1)) (j : Fin (n + 1)) :
      ‖((shiftedTrivialTuple F m n s (i.castAdd (n + 1)) /
        shiftedTrivialTuple F m n s (j.natAdd (m + 1)) : ℂˣ) : ℂ)‖ < 1 := by
    rw [shiftedTrivialTuple_ratio,
      HighlyRamified.norm_spectralPoint (zero_lt_one.trans (T₀).residueCardinality_gt_one)]
    have hqR : (1 : ℝ) < q₀ := by exact_mod_cast (T₀).residueCardinality_gt_one
    exact Real.rpow_lt_one_of_one_lt_of_neg hqR (neg_neg_of_pos hs)
  let μ := (OpenCell.haarK F).measure
  refine ⟨integrable_blockSwapSphericalSection ϖ₀ hq _ ho μ hnorm, ?_⟩
  rw [show OpenCell.matrixHaar F (n + 1) (m + 1) = blockSwapMatrixMeasure (m + 1) (n + 1) μ by rfl,
    integral_blockSwapSphericalSection ϖ₀ hq _ ho μ (OpenCell.haarK_integers F) hnorm]
  simp only [shiftedTrivialTuple_ratio, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, Nat.mul_comm (n + 1) (m + 1)]
  have hq1 : (((PositiveSpherical.residueUnit F.Carrier : ℝ≥0) : ℝ) : ℂ)⁻¹ =
      spectralPoint q₀ 1 := by
    rw [PositiveSpherical.residueUnit_val]
    push_cast
    change (q₀ : ℂ)⁻¹ = spectralPoint q₀ 1
    simp [spectralPoint, Complex.cpow_neg, Complex.cpow_one]
  rw [gindikinKarpelevichFactor, hq1, spectralPoint_add (T₀).residueCardinality_gt_one, mul_comm]

section Operator

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

local notation "hm" => Nat.succ_pos m
local notation "hn" => Nat.succ_pos n
local notation "μ" => OpenCell.matrixHaar F (n + 1) (m + 1)
local notation "sourceDomain" => PadicField.TopologicalData.shahidiSourceDomain T₀ hm hn
local notation "targetEval" => PadicField.TopologicalData.shahidiTargetEval T₀ hm hn
local notation "K₀" => maximalCompact T₀ ((m + 1) + (n + 1))

/-- On a right-spherical section with trivial inducing tuples, the scalar evaluation
of the unsigned intertwiner is the product of the block-swap root factors. -/
theorem sphericalShahidiIntertwining_scalar {s : ℂ} (hs : 0 < s.re)
    (hμ : IsModulusScaling hm hn (T₀).shahidiAbsoluteValue μ)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (f : sourceDomain s π₁ π₂ μ) (v₁ : V₁) (v₂ : V₂)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (hf : eval s π₁ π₂ f.val 1 = pairTensor v₁ v₂)
    (hfix : ∀ g k, k ∈ K₀ → eval s π₁ π₂ f.val (g * k) = eval s π₁ π₂ f.val g)
    (h₁ : ∀ g, ℓ₁ (π₁ g v₁) =
      value ϖ₀ m (sphericalSection ϖ₀ m (show IsResidueCardinality (F := F.Carrier) q₀ from rfl)
        (fun _ => 1)) g)
    (h₂ : ∀ g, ℓ₂ (π₂ g v₂) =
      value ϖ₀ n (sphericalSection ϖ₀ n (show IsResidueCardinality (F := F.Carrier) q₀ from rfl)
        (fun _ => 1)) g) :
    pairFunctional ℓ₁ ℓ₂ (pairFlip.symm
      (targetEval s π₁ π₂ ((T₀).shahidiIntertwining hm hn s π₁ π₂ hμ hπ₁ hπ₂ f) 1)) =
        ((1 - spectralPoint q₀ (1 + s)) / (1 - spectralPoint q₀ s)) ^ ((m + 1) * (n + 1)) := by
  have heq := pairEval_blockSwap_eq F π₁ π₂ s f.val v₁ v₂ ℓ₁ ℓ₂ hf hfix h₁ h₂
  obtain ⟨hi, hI⟩ := integral_blockSwapTrivialTuple (m := m) (n := n) F hs
  have he : (fun Y => pairFunctional ℓ₁ ℓ₂
      (intertwiningIntegrand (m + 1) (n + 1) 1 (fieldFunction s π₁ π₂ f.val) Y))
      =ᵐ[μ] blockSwapSphericalSection ϖ₀
        (show IsResidueCardinality (F := F.Carrier) q₀ from rfl)
        (shiftedTrivialTuple F m n s) := ae_of_all μ heq
  exact ((T₀).shahidiIntertwining_eval_linear hm hn s π₁ π₂ hμ hπ₁ hπ₂ f 1
    (pairFunctional ℓ₁ ℓ₂) (hi.congr he.symm)).trans ((integral_congr_ae he).trans hI)

/-- The unsigned intertwiner preserves right invariance of the section under
the maximal compact subgroup. -/
theorem shahidiIntertwining_rightSpherical {s : ℂ}
    (hμ : IsModulusScaling hm hn (T₀).shahidiAbsoluteValue μ)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (f : sourceDomain s π₁ π₂ μ)
    (hfix : ∀ g k, k ∈ K₀ → eval s π₁ π₂ f.val (g * k) = eval s π₁ π₂ f.val g) :
    ∀ g k, k ∈ K₀ →
      targetEval s π₁ π₂ ((T₀).shahidiIntertwining hm hn s π₁ π₂ hμ hπ₁ hπ₂ f) (g * k) =
      targetEval s π₁ π₂ ((T₀).shahidiIntertwining hm hn s π₁ π₂ hμ hπ₁ hπ₂ f) g := by
  let B := twoBlocks (m + 1) (n + 1) hm hn
  let := (T₀).leviTopologicalGroup B
  intro g k hk
  apply pairFlip.symm.injective
  have h := (T₀).hasIntegral_shahidiIntertwining hm hn s hμ hπ₁ hπ₂ f (g * k)
  simp_rw [← mul_assoc, hfix _ k hk] at h
  exact h.unique ((T₀).leviCompactOpenCofinal B) (isSmooth_pairRepresentation hm hn hπ₁ hπ₂)
    ((T₀).hasIntegral_shahidiIntertwining hm hn s hμ hπ₁ hπ₂ f g)

/-- The compact-fixed coefficient tensors form a line when the two
compact-fixed factor spaces are detected by the specified scalar tests. -/
theorem pairTensor_eq_pairFunctional_smul (v₁ : V₁) (v₂ : V₂)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (h₁ : ∀ w, (∀ k ∈ maximalCompact T₀ (m + 1), π₁ k w = w) → w = ℓ₁ w • v₁)
    (h₂ : ∀ w, (∀ k ∈ maximalCompact T₀ (n + 1), π₂ k w = w) → w = ℓ₂ w • v₂)
    (x : PiTensorProduct ℂ (pairCarrier V₁ V₂))
    (hx : ∀ l : (twoBlocks (m + 1) (n + 1) hm hn).Levi F.Carrier,
      (∀ i, l i ∈ maximalCompact T₀ ((twoBlocks (m + 1) (n + 1) hm hn).size i)) →
        pairRepresentation hm hn π₁ π₂ l x = x) :
    x = pairFunctional ℓ₁ ℓ₂ x • pairTensor v₁ v₂ := by
  classical
  let B := twoBlocks (m + 1) (n + 1) hm hn
  let K (i : Fin 2) := maximalCompact T₀ (B.size i)
  let P (i : Fin 2) := (pairFactorFunctional ℓ₁ ℓ₂ i).smulRight (pairVector v₁ v₂ i)
  have hP : PiTensorProduct.map P = (pairFunctional ℓ₁ ℓ₂).smulRight (pairTensor v₁ v₂) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro w
    change PiTensorProduct.map P (PiTensorProduct.tprod ℂ w) =
      pairFunctional ℓ₁ ℓ₂ (PiTensorProduct.tprod ℂ w) • pairTensor v₁ v₂
    rw [PiTensorProduct.map_tprod, pairFunctional_tprod]
    calc
      PiTensorProduct.tprod ℂ (fun i => P i (w i)) =
          (∏ i, pairFactorFunctional ℓ₁ ℓ₂ i (w i)) • pairTensor v₁ v₂ :=
        (PiTensorProduct.tprod ℂ).map_smul_univ _ _
      _ = _ := by rw [Fin.prod_univ_two]
  have hfixed : PiTensorProduct.map P x = x := by
    refine FiniteTensor.map_eq_of_forall_fixed (A := fun i => K i)
      (fun i a => pairFamily π₁ π₂ i (a : GeneralLinear (B.size i) F.Carrier)) P ?_ x ?_
    · intro i
      fin_cases i
      · intro w hw
        exact (h₁ w (fun k hk => hw ⟨k, hk⟩)).symm
      · intro w hw
        exact (h₂ w (fun k hk => hw ⟨k, hk⟩)).symm
    · intro i a
      rw [← FiniteTensor.external_mulSingle]
      apply hx
      intro j
      by_cases hj : j = i
      · subst j
        rw [Pi.mulSingle_eq_same]
        exact a.property
      · rw [Pi.mulSingle_eq_of_ne hj]
        exact (K j).one_mem
  rw [hP] at hfixed
  exact hfixed.symm

/-- Arithmetic reindexing carries the integral maximal compact into the
integral maximal compact in the other presentation of the rank. -/
theorem swapRank_mem_maximalCompact {k : GeneralLinear ((n + 1) + (m + 1)) F.Carrier}
    (hk : k ∈ maximalCompact T₀ ((n + 1) + (m + 1))) :
    swapRank (m + 1) (n + 1) F.Carrier k ∈ K₀ := by
  have h := (GeneralLinearGroup.mem_integralSubgroup _ _ k).mp hk
  apply (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact h.1 ((finCongr (Nat.add_comm (n + 1) (m + 1))).symm i)
      ((finCongr (Nat.add_comm (n + 1) (m + 1))).symm j)
  · rw [← map_inv]
    exact h.2 ((finCongr (Nat.add_comm (n + 1) (m + 1))).symm i)
      ((finCongr (Nat.add_comm (n + 1) (m + 1))).symm j)

/-- Evaluating a right-spherical section at the identity gives a tensor fixed
by the product of the two Levi maximal compact subgroups. -/
theorem shahidiTargetEval_one_fixed {s : ℂ}
    (f : (T₀).ShahidiTargetSpace hm hn s π₁ π₂)
    (hfix : ∀ g k, k ∈ K₀ → targetEval s π₁ π₂ f (g * k) = targetEval s π₁ π₂ f g)
    (l : (twoBlocks (n + 1) (m + 1) hn hm).Levi F.Carrier)
    (hl : ∀ i, l i ∈ maximalCompact T₀ ((twoBlocks (n + 1) (m + 1) hn hm).size i)) :
    pairRepresentation hn hm π₂ π₁ l (targetEval s π₁ π₂ f 1) = targetEval s π₁ π₂ f 1 := by
  let B := twoBlocks (n + 1) (m + 1) hn hm
  let P := B.leviInParabolic F.Carrier l
  have hp : (P : GeneralLinear (n + 1 + (m + 1)) F.Carrier) = blockSum (l 0, l 1) := by
    rw [BlockShape.leviInParabolic_val, twoBlocks_leviEmbedding]
  have hk : (P : GeneralLinear (n + 1 + (m + 1)) F.Carrier) ∈
      maximalCompact T₀ (n + 1 + (m + 1)) := by
    rw [hp]
    refine (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
      ((Conductor.mem_integralSubgroup _ _ _).mp (OpenCell.blockSum_mem_integralSubgroup ?_ ?_))
    · exact (Conductor.mem_integralSubgroup _ _ _).mpr
        ((GeneralLinearGroup.mem_integralSubgroup _ _ _).mp (hl 0))
    · exact (Conductor.mem_integralSubgroup _ _ _).mpr
        ((GeneralLinearGroup.mem_integralSubgroup _ _ _).mp (hl 1))
  have hfixed := hfix 1 _ (swapRank_mem_maximalCompact F hk)
  rw [one_mul] at hfixed
  have hcov := (T₀).shahidiTarget_covariant_swapRank hm hn s π₁ π₂ f P 1
  rw [mul_one, show B.leviProjection F.Carrier P = l from B.leviProjection_section F.Carrier l] at hcov
  have hd (i : Fin 2) : (T₀).normalizedAbs (l i).val.det = 1 := by
    change (((T₀).determinantNorm _ (l i) : ℝ≥0) : ℝ) = 1
    rw [determinantNorm_eq_one_of_mem_integralSubgroup _ (hl i)]
    rfl
  simp only [hd, Complex.ofReal_one, Complex.one_cpow, mul_one, one_smul] at hcov
  exact hcov.symm.trans hfixed

private theorem sphericalShahidiSource_ext {s : ℂ} (f f' : source s π₁ π₂)
    (hf : ∀ g k, k ∈ K₀ → eval s π₁ π₂ f (g * k) = eval s π₁ π₂ f g)
    (hf' : ∀ g k, k ∈ K₀ → eval s π₁ π₂ f' (g * k) = eval s π₁ π₂ f' g)
    (h₁ : eval s π₁ π₂ f 1 = eval s π₁ π₂ f' 1) : f = f' := by
  let B := twoBlocks (m + 1) (n + 1) hm hn
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change eval s π₁ π₂ f g = eval s π₁ π₂ f' g
  obtain ⟨q, hq, k, hk, rfl⟩ := exists_parabolic_mul_maximalCompact T₀ B g
  rw [hf q k hk, hf' q k hk]
  have h := (T₀).shahidiSource_covariant hm hn s π₁ π₂ f ⟨q, hq⟩ 1
  have h' := (T₀).shahidiSource_covariant hm hn s π₁ π₂ f' ⟨q, hq⟩ 1
  rw [h₁] at h
  exact (by simpa only [mul_one] using h.trans h'.symm)

/-- In the reversed source presentation, a spherical target section is the
scalar measured at the identity times the normalized spherical section. -/
theorem sphericalShahidiTarget_reindex_eq_smul {s : ℂ}
    (t : (T₀).ShahidiTargetSpace hm hn s π₁ π₂)
    (f : (T₀).ShahidiSourceSpace hn hm (-s) π₂ π₁)
    (v₁ : V₁) (v₂ : V₂) (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (h₁ : ∀ w, (∀ k ∈ maximalCompact T₀ (m + 1), π₁ k w = w) → w = ℓ₁ w • v₁)
    (h₂ : ∀ w, (∀ k ∈ maximalCompact T₀ (n + 1), π₂ k w = w) → w = ℓ₂ w • v₂)
    (ht : ∀ g k, k ∈ K₀ → targetEval s π₁ π₂ t (g * k) = targetEval s π₁ π₂ t g)
    (hf : ∀ g k, k ∈ maximalCompact T₀ ((n + 1) + (m + 1)) →
      (T₀).shahidiSourceEval hn hm (-s) π₂ π₁ f (g * k) = (T₀).shahidiSourceEval hn hm (-s) π₂ π₁ f g)
    (hf₁ : (T₀).shahidiSourceEval hn hm (-s) π₂ π₁ f 1 = pairTensor v₂ v₁) :
    (T₀).normalizedProductInducedRankCastEquiv (twoBlocks (n + 1) (m + 1) hn hm)
        (Nat.add_comm (n + 1) (m + 1)) (V := pairCarrier V₂ V₁) ((T₀).shahidiTwistedPair (-s) π₂ π₁) t =
      pairFunctional ℓ₂ ℓ₁ (targetEval s π₁ π₂ t 1) • f := by
  let c := pairFunctional ℓ₂ ℓ₁ (targetEval s π₁ π₂ t 1)
  let t' := (T₀).normalizedProductInducedRankCastEquiv (twoBlocks (n + 1) (m + 1) hn hm)
    (Nat.add_comm (n + 1) (m + 1)) (V := pairCarrier V₂ V₁) ((T₀).shahidiTwistedPair (-s) π₂ π₁) t
  change t' = c • f
  have he (g : GeneralLinear (n + 1 + (m + 1)) F.Carrier) :
      (T₀).shahidiSourceEval hn hm (-s) π₂ π₁ t' g =
        targetEval s π₁ π₂ t (swapRank (m + 1) (n + 1) F.Carrier g) := rfl
  apply sphericalShahidiSource_ext F π₂ π₁
  · intro g k hk
    rw [he, he, map_mul, ht _ _ (swapRank_mem_maximalCompact F hk)]
  · intro g k hk
    change (T₀).shahidiSourceFunction hn hm (-s) π₂ π₁ (c • f) (g * k) =
      (T₀).shahidiSourceFunction hn hm (-s) π₂ π₁ (c • f) g
    rw [map_smul]
    change c • (T₀).shahidiSourceEval hn hm (-s) π₂ π₁ f (g * k) =
      c • (T₀).shahidiSourceEval hn hm (-s) π₂ π₁ f g
    rw [hf g k hk]
  · rw [he, map_one]
    change targetEval s π₁ π₂ t 1 = (T₀).shahidiSourceFunction hn hm (-s) π₂ π₁ (c • f) 1
    rw [map_smul, Pi.smul_apply, PadicField.TopologicalData.shahidiSourceFunction_apply, hf₁]
    exact pairTensor_eq_pairFunctional_smul F π₂ π₁ v₂ v₁ ℓ₂ ℓ₁ h₂ h₁ _
      (shahidiTargetEval_one_fixed F π₁ π₂ t ht)

end Operator

end BlockSwap

end Langlands.Shahidi
