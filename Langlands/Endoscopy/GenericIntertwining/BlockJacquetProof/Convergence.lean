import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.TensorGrowth
import Langlands.Representation.Classification.MaximalConeExponents
import Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonProof

/-!
# Ordinary convergence of the block Jacquet integral

For irreducible tempered blocks and a Levi Whittaker functional, the Jacquet integral on the
reversed block radical converges absolutely for every section once
`Re(s_i - s_j)` exceeds one bound for all `i < j`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized
open MeasureTheory HarmonicAnalysis Whittaker
open scoped NNReal ENNReal

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance convSecondCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

section Cell

variable {m : ℕ} (B : BlockShape (m + 1))

/-- Entries above the diagonal of the opposite block radical vanish. -/
theorem oppositeUnipotent_apply_of_lt {g : GeneralLinear (m + 1) F.Carrier}
    (hg : g ∈ B.oppositeUnipotentSubgroup F.Carrier) {x y : Fin (m + 1)} (hxy : x < y) :
    g x y = 0 := by
  obtain ⟨h1, h2⟩ := (B.mem_oppositeUnipotentSubgroup_iff_blockIndex F.Carrier g).mp hg
  rcases (Geometric.blockIndex_monotone B hxy.le).lt_or_eq with h | h
  · exact h1 x y h
  · rw [h2 x y h]
    simp [hxy.ne]

theorem long_eq_weylRepresentative :
    long F B = weylRepresentative (F := F) B (Fin.revPerm : Equiv.Perm (Fin B.length)) :=
  long_eq F B

/-- The reversed block radical is the inversion subgroup of the longest block permutation. -/
theorem reverse_unipotentSubgroup_eq :
    B.reverse.unipotentSubgroup F.Carrier =
      inversionUnipotent F.Carrier
        (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹) := by
  apply le_antisymm
  · intro n hn
    rw [mem_inversionUnipotent_iff]
    refine ⟨B.reverse.unipotentSubgroup_le_upperUnipotent hn, fun i j hij => ?_⟩
    have hopp := (mem_reverse F B n).mp hn
    have h0 := oppositeUnipotent_apply_of_lt F B hopp hij
    rw [long_eq_weylRepresentative, weylRepresentative_inv_conj_entry] at h0
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h0
    have ht : ∀ a, titsSignEntry F
        (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹) a ≠ 0 := fun a h => by
      have := titsSignEntry_mul_self F
        (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹) a
      rw [h, zero_mul] at this
      exact zero_ne_one this
    rcases mul_eq_zero.mp h0 with h | h
    · exact (mul_eq_zero.mp h).resolve_left (ht _)
    · exact absurd h (ht _)
  · intro n hn
    exact inversionUnipotent_le_unipotentSubgroup F B Fin.revPerm hn

/-- Inversion coordinates on the reversed block radical. -/
def reverseCoordinates :
    (InversionRoot (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹) →
      F.Carrier) ≃ₜ B.reverse.unipotentSubgroup F.Carrier where
  toFun X := ⟨((inversionCoordinates _).symm X : GeneralLinear (m + 1) F.Carrier),
    (reverse_unipotentSubgroup_eq F B).ge ((inversionCoordinates _).symm X).2⟩
  invFun n := inversionCoordinates _ ⟨n.val, (reverse_unipotentSubgroup_eq F B).le n.2⟩
  left_inv X := by
    simp only
    rw [show (⟨((inversionCoordinates _).symm X : GeneralLinear (m + 1) F.Carrier), _⟩ :
      inversionUnipotent F.Carrier _) = (inversionCoordinates _).symm X from rfl,
      Homeomorph.apply_symm_apply]
  right_inv n := by
    apply Subtype.ext
    simp
  continuous_toFun :=
    (continuous_subtype_val.comp (inversionCoordinates _).symm.continuous).subtype_mk _
  continuous_invFun :=
    (inversionCoordinates _).continuous.comp (continuous_subtype_val.subtype_mk _)

theorem reverseCoordinates_val (X : InversionRoot
    (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹) → F.Carrier) :
    ((reverseCoordinates F B X : B.reverse.unipotentSubgroup F.Carrier) :
      GeneralLinear (m + 1) F.Carrier) = ((inversionCoordinates _).symm X : _) :=
  rfl

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  [MeasurableSpace (GeneralLinear (m + 1) F.Carrier)] [BorelSpace (GeneralLinear (m + 1) F.Carrier)]
  (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]

/-- The product measure in inversion coordinates, on the reversed block radical. -/
def reverseMeasure : Measure (B.reverse.unipotentSubgroup F.Carrier) :=
  (Measure.pi fun _ => μ).map (reverseCoordinates F B)

theorem reverseMeasure_isHaar : (reverseMeasure F B μ).IsHaarMeasure := by
  let Φ := reverseCoordinates F B
  have hΦ : Measurable Φ := Φ.continuous.measurable
  have hinv : Measure.IsMulLeftInvariant (reverseMeasure F B μ) := by
    refine ⟨fun a => ?_⟩
    let a' : inversionUnipotent F.Carrier
        (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹) :=
      ⟨a.val, (reverse_unipotentSubgroup_eq F B).le a.2⟩
    have hT := inversionCoordinates_mul_measurePreserving μ a'
    have hcomp : (fun x => a * x) ∘ Φ =
        Φ ∘ fun X => inversionCoordinates _ (a' * (inversionCoordinates _).symm X) := by
      funext X
      apply Subtype.ext
      simp [Φ, reverseCoordinates_val, a']
    rw [reverseMeasure, Measure.map_map
      (show Measurable fun x => a * x from (continuous_const.mul continuous_id).measurable) hΦ, hcomp,
      ← Measure.map_map hΦ hT.measurable, hT.map_eq]
  have hopen : Measure.IsOpenPosMeasure (reverseMeasure F B μ) :=
    Φ.continuous.isOpenPosMeasure_map Φ.surjective
  have hfin : IsFiniteMeasureOnCompacts (reverseMeasure F B μ) := by
    refine ⟨fun K hK => ?_⟩
    rw [reverseMeasure, Measure.map_apply hΦ hK.isClosed.measurableSet]
    have : Φ ⁻¹' K = Φ.symm '' K := by rw [Φ.image_symm]
    rw [this]
    exact (hK.image Φ.symm.continuous).measure_lt_top
  constructor

instance reverse_locallyCompact : LocallyCompactSpace (B.reverse.unipotentSubgroup F.Carrier) :=
  (reverseCoordinates F B).locallyCompactSpace_iff.mp inferInstance

instance reverse_secondCountable :
    SecondCountableTopology (B.reverse.unipotentSubgroup F.Carrier) :=
  (reverseCoordinates F B).symm.secondCountableTopology

/-- By uniqueness of Haar measure, the Jacquet cell measure is a multiple of the product
measure in inversion coordinates. -/
theorem jacquetCell_eq_smul :
    ∃ c : ℝ≥0, (jacquetCell F B μ).μ = (c : ℝ≥0∞) • reverseMeasure F B μ := by
  let ν : Measure (B.reverse.unipotentSubgroup F.Carrier) := (jacquetCell F B μ).μ
  have hν : ν.IsHaarMeasure := (jacquetCell F B μ).haar
  have hR := reverseMeasure_isHaar F B μ
  exact ⟨_, Measure.isMulLeftInvariant_eq_smul ν (reverseMeasure F B μ)⟩

/-- Integrability on the Jacquet cell follows from integrability in inversion coordinates. -/
theorem integrable_of_comp_reverseCoordinates {g : B.reverse.unipotentSubgroup F.Carrier → ℝ}
    (hg : Integrable (g ∘ reverseCoordinates F B) (Measure.pi fun _ => μ)) :
    Integrable g (jacquetCell F B μ).μ := by
  obtain ⟨c, hc⟩ := jacquetCell_eq_smul F B μ
  rw [hc]
  refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
  exact (reverseCoordinates F B).measurableEmbedding.integrable_map_iff.mpr hg

end Cell

section Majorant

open Langlands.GeneralLinear.PositiveSpherical Langlands.GeneralLinear.IwasawaMinor

variable {m : ℕ} (B : BlockShape (m + 1)) [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]

/-- The spherical majorant is integrable in inversion coordinates under the
Gindikin–Karpelevich root condition. -/
theorem integrable_sphericalMajorant (β : Fin (m + 1) → ℝ≥0ˣ)
    (hβ : RootCondition F.Carrier
      (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹) (sphericalChar β)) :
    Integrable (fun X : InversionRoot
        (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹) → F.Carrier =>
      (spherical (ord_uniformizerUnit F) (sphericalChar β)
        ((permutation (m + 1) F.Carrier
          (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹))⁻¹ *
          ((inversionCoordinates _).symm X).val * 1)).toReal) (Measure.pi fun _ => μ) := by
  refine integrable_toReal_of_lintegral_ne_top ?_ ?_
  · refine ((continuous_spherical _ _).comp ?_).measurable.aemeasurable
    exact (continuous_const.mul
      (continuous_subtype_val.comp (inversionCoordinates _).symm.continuous)).mul continuous_const
  · exact (intertwining_spherical_lt_top (ord_uniformizerUnit F) μ _ hβ 1).ne

end Majorant

section Growth

variable {m : ℕ} (B : BlockShape (m + 1))

/-- The blocks of a Levi element have norm at most the norm of the element. -/
theorem blockNorm_leviEquiv_symm_le (x : B.leviSubgroup F.Carrier) (i : Fin B.length) :
    blockNorm F ((B.leviEquiv F.Carrier).symm x i) ≤
      residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) := by
  let := (LocalField.residueNormalizedAbsoluteValue F.Carrier).toNormedField
  have hent : ∀ (y : B.leviSubgroup F.Carrier) (a b : Fin (B.size i)),
      (((B.leviEquiv F.Carrier).symm y i : GeneralLinear (B.size i) F.Carrier) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F.Carrier) a b =
        ((y : GeneralLinear (m + 1) F.Carrier) : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier)
          (B.index i a) (B.index i b) := by
    intro y a b
    conv_rhs => rw [← (B.leviEquiv F.Carrier).apply_symm_apply y]
    exact (B.leviEmbedding_apply_same F.Carrier _ i a b).symm
  refine HarishChandraSchwartz.glNorm_le (fun a b => ?_) (fun a b => ?_)
  · rw [hent]
    exact HarishChandraSchwartz.norm_le_glNorm _ _ _
  · have hinv : ((B.leviEquiv F.Carrier).symm x i)⁻¹ = (B.leviEquiv F.Carrier).symm x⁻¹ i := by
      rw [map_inv, Pi.inv_apply]
    rw [hinv, hent, Subgroup.coe_inv]
    exact HarishChandraSchwartz.norm_inv_le_glNorm _ _ _

variable (π : Blocks.{u, v} F.canonicalTopologicalData B)

/-- **Growth on the embedded Levi.** `|ω(π_0(x) w)| ≤ C_w ‖x‖^D`. -/
theorem exists_levi_growth (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation) :
    ∃ D : ℕ, ∀ w : BlockTensor F.canonicalTopologicalData B π, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : B.leviSubgroup F.Carrier, ‖ω (leviAction F B π 0 x w)‖ ≤
        C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D := by
  obtain ⟨D, hD⟩ := exists_tensor_growth F B π ψ ω hπ hω
  refine ⟨D * B.length, fun w => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hD w
  refine ⟨C, hC0, fun x => ?_⟩
  have h := hC ((B.leviEquiv F.Carrier).symm x)
  have hle : ∏ i, blockNorm F ((B.leviEquiv F.Carrier).symm x i) ^ D ≤
      residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ (D * B.length) := by
    rw [pow_mul, ← Fin.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg ?_ D) fun i _ =>
      pow_le_pow_left₀ ?_ (blockNorm_leviEquiv_symm_le F B x i) D
    · exact zero_le_one.trans (one_le_blockNorm F _)
    · exact zero_le_one.trans (one_le_blockNorm F _)
  calc ‖ω (leviAction F B π 0 x w)‖ =
        ‖ω ((leviTensor F.canonicalTopologicalData B π 0).representation
          ((B.leviEquiv F.Carrier).symm x) w)‖ := rfl
    _ ≤ C * ∏ i, blockNorm F ((B.leviEquiv F.Carrier).symm x i) ^ D := h
    _ ≤ C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ (D * B.length) :=
      mul_le_mul_of_nonneg_left hle hC0

end Growth

section Pointwise

open Langlands.GeneralLinear.PositiveSpherical Langlands.GeneralLinear.IwasawaMinor

variable {m : ℕ} (B : BlockShape (m + 1)) (π : Blocks.{u, v} F.canonicalTopologicalData B)

/-- **Pointwise bound.** If the untwisted Levi coefficients of the values of `f` on
`K w⁻¹` grow at most like `C ‖x‖^D`, then on the inversion subgroup of the longest block
permutation `|ω(f(w⁻¹ n))|` is at most `C` times the spherical function of the comparison
character of `χ_s` at `τ⁻¹ n`. -/
theorem norm_eval_long_le (s : Fin B.length → ℂ)
    (f : (standard F B).sections (leviAction F B π s))
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)) (D : ℕ) (C : ℝ)
    (hC0 : 0 ≤ C)
    (hC : ∀ κ : compactOpen F (m + 1), ∀ x : B.leviSubgroup F.Carrier,
      ‖ω (leviAction F B π 0 x ((standard F B).eval (leviAction F B π s) f
        ((κ : GeneralLinear (m + 1) F.Carrier) * (long F B)⁻¹)))‖ ≤
          C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D)
    (n : inversionUnipotent F.Carrier
      (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹)) :
    ‖ω ((standard F B).eval (leviAction F B π s) f ((long F B)⁻¹ * n.val))‖ ≤
      C * (spherical (ord_uniformizerUnit F)
        (sphericalChar (betaChar F B ((m + 1) * D)
          (parameterMap F B (parameterPoint F.canonicalTopologicalData s))))
        ((permutation (m + 1) F.Carrier
          (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹))⁻¹ *
            n.val * 1)).toReal := by
  set χ := parameterMap F B (parameterPoint F.canonicalTopologicalData s) with hχ
  obtain ⟨q, κ, hqκ⟩ := exists_parabolic_mul_compactOpen F B
    ((inversionSection F B Fin.revPerm n : targetRadical F B Fin.revPerm) :
      GeneralLinear (m + 1) F.Carrier)
  set v := (standard F B).eval (leviAction F B π s) f
    ((κ : GeneralLinear (m + 1) F.Carrier) * (long F B)⁻¹) with hv
  set r := B.generalSemidirectDecomposition.projection q with hr
  have hsplit : (long F B)⁻¹ * n.val = (q : GeneralLinear (m + 1) F.Carrier) *
      ((κ : GeneralLinear (m + 1) F.Carrier) * (long F B)⁻¹) := by
    rw [← mul_assoc, ← hqκ, inversionSection_val, ← long_eq_weylRepresentative]
    group
  have hhalf : (((standard F B).half.toMonoidHom q : ℂˣ) : ℂ) =
      ((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        B.generalSemidirectDecomposition.levi_le_normalizer r : ℂˣ) : ℂ) := by
    have h := Aubert.General.closedHalfCharacter_eq_comp_projection
      B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
      (sourceRadical_isUnimodular F B)
    exact congrArg Units.val (DFunLike.congr_fun h q)
  have htw : leviAction F B π s r v = ((χ.val r : ℂˣ) : ℂ) • leviAction F B π 0 r v := by
    change inducingAction F B π s r v = _
    rw [inducingAction_eq_twist]
    rfl
  have hnorm : ‖ω ((standard F B).eval (leviAction F B π s) f ((long F B)⁻¹ * n.val))‖ =
      ‖((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        B.generalSemidirectDecomposition.levi_le_normalizer r : ℂˣ) : ℂ)‖ *
        (‖((χ.val r : ℂˣ) : ℂ)‖ * ‖ω (leviAction F B π 0 r v)‖) := by
    rw [hsplit]
    erw [OpenCell.eval_mul (standard F B) (leviAction F B π s) f q]
    change ‖ω ((((standard F B).half.toMonoidHom q : ℂˣ) : ℂ) • leviAction F B π s r v)‖ = _
    rw [map_smul, norm_smul, hhalf, htw, map_smul, norm_smul]
  have hβ : ∀ i, ((((increment (omegaUnif F B χ) i)⁻¹ *
      residueUnit F.Carrier ^ ((m + 1) * D) : ℝ≥0ˣ) : ℝ≥0)) ≤
        (betaChar F B ((m + 1) * D) χ i : ℝ≥0) := by
    intro i
    rw [betaChar, ← NNReal.coe_le_coe]
    simp only [Units.val_mul, NNReal.coe_mul]
    have h2 : (((twoUnit : ℝ≥0ˣ) : ℝ≥0) : ℝ) = 2 := by simp [twoUnit]
    rw [h2]
    have ha : 0 ≤ ((((increment (omegaUnif F B χ) i)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
      NNReal.coe_nonneg _
    have hc : 0 ≤ (((residueUnit F.Carrier ^ ((m + 1) * D) : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
      NNReal.coe_nonneg _
    nlinarith [mul_nonneg ha hc]
  have hw := weight_le_spherical F B Fin.revPerm χ
    (fun x => residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D) D (fun _ => le_rfl)
    n q κ hqκ (betaChar F B ((m + 1) * D) χ) hβ
  rw [spherical_inversionSection] at hw
  rw [hnorm]
  calc _ ≤ ‖((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        B.generalSemidirectDecomposition.levi_le_normalizer r : ℂˣ) : ℂ)‖ *
        (‖((χ.val r : ℂˣ) : ℂ)‖ *
          (C * residueGLNorm F (r : GeneralLinear (m + 1) F.Carrier) ^ D)) := by
        gcongr
        exact hC κ r
    _ = C * (‖((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        B.generalSemidirectDecomposition.levi_le_normalizer r : ℂˣ) : ℂ)‖ *
        (‖((χ.val r : ℂˣ) : ℂ)‖ *
          residueGLNorm F (r : GeneralLinear (m + 1) F.Carrier) ^ D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw hC0

end Pointwise

section Assembly

open Langlands.GeneralLinear.PositiveSpherical Langlands.GeneralLinear.IwasawaMinor

/-- **Convergence for positive rank.** -/
theorem exists_integrable_jacquet_succ {m : ℕ} (B : BlockShape (m + 1))
    [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    [MeasurableSpace (GeneralLinear (m + 1) F.Carrier)]
    [BorelSpace (GeneralLinear (m + 1) F.Carrier)]
    (π : Blocks.{u, v} F.canonicalTopologicalData B) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation) :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ, (∀ i j, i < j → c < (s i - s j).re) →
      ∀ f : (standard F B).sections (leviAction F B π s),
        Integrable ((jacquetCell F B μ).integrand (entrywiseCharacter ψ.complex (m + 1))
          (standard F B) (leviAction F B π s) ω f) (jacquetCell F B μ).μ := by
  classical
  obtain ⟨D, hD⟩ := exists_levi_growth F B π ψ ω hπ hω
  obtain ⟨c, hc⟩ := exists_forall_mem_decayRegion F B
    (Fin.revPerm : Equiv.Perm (Fin B.length)) ((m + 1) * D)
  refine ⟨c, fun s hs f => ?_⟩
  have hχ : parameterMap F B (parameterPoint F.canonicalTopologicalData s) ∈
      decayRegion F B (Fin.revPerm : Equiv.Perm (Fin B.length)) ((m + 1) * D) :=
    hc s fun kl hkl => hs _ _ (Finset.mem_filter.mp hkl).2.1
  have hloc : IsLocallyConstant ((standard F B).eval (leviAction F B π s) f) :=
    Induction.eval_isLocallyConstant _ _ f
  have hfin : (Set.range fun κ : compactOpen F (m + 1) =>
      (standard F B).eval (leviAction F B π s) f
        ((κ : GeneralLinear (m + 1) F.Carrier) * (long F B)⁻¹)).Finite := by
    have : CompactSpace (compactOpen F (m + 1)) :=
      isCompact_iff_compactSpace.mp (isCompact_compactOpen F (m + 1))
    exact (hloc.comp_continuous (continuous_subtype_val.mul continuous_const)).range_finite
  choose Cw hCw0 hCw using hD
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : compactOpen F (m + 1),
      ∀ x : B.leviSubgroup F.Carrier,
      ‖ω (leviAction F B π 0 x ((standard F B).eval (leviAction F B π s) f
        ((κ : GeneralLinear (m + 1) F.Carrier) * (long F B)⁻¹)))‖ ≤
        C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D := by
    refine ⟨∑ w ∈ hfin.toFinset, Cw w, Finset.sum_nonneg fun w _ => hCw0 w, fun κ x => ?_⟩
    have hw : (standard F B).eval (leviAction F B π s) f
        ((κ : GeneralLinear (m + 1) F.Carrier) * (long F B)⁻¹) ∈ hfin.toFinset :=
      hfin.mem_toFinset.2 ⟨κ, rfl⟩
    refine (hCw _ x).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (residueGLNorm_nonneg F _) D))
    exact Finset.single_le_sum (f := Cw) (fun w _ => hCw0 w) hw
  let ν : Measure (B.reverse.unipotentSubgroup F.Carrier) := (jacquetCell F B μ).μ
  have hGint : Integrable (fun n : B.reverse.unipotentSubgroup F.Carrier =>
      C * (spherical (ord_uniformizerUnit F)
        (sphericalChar (betaChar F B ((m + 1) * D)
          (parameterMap F B (parameterPoint F.canonicalTopologicalData s))))
        ((permutation (m + 1) F.Carrier
          (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹))⁻¹ *
            (n : GeneralLinear (m + 1) F.Carrier) * 1)).toReal) ν := by
    refine integrable_of_comp_reverseCoordinates F B μ ?_
    exact (integrable_sphericalMajorant F B μ (betaChar F B ((m + 1) * D)
      (parameterMap F B (parameterPoint F.canonicalTopologicalData s))) hχ).const_mul C
  have hfun : (jacquetCell F B μ).integrand (entrywiseCharacter ψ.complex (m + 1))
      (standard F B) (leviAction F B π s) ω f =
      fun n : B.reverse.unipotentSubgroup F.Carrier =>
        ω ((standard F B).eval (leviAction F B π s) f
          ((long F B)⁻¹ * (n : GeneralLinear (m + 1) F.Carrier))) *
        (ψ.complex (∑ i : Fin m, ((n : GeneralLinear (m + 1) F.Carrier) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier) i.castSucc i.succ))⁻¹ := by
    funext n
    change ω ((standard F B).eval (leviAction F B π s) f ((long F B)⁻¹ * n.val)) *
      ((entrywiseCharacter ψ.complex (m + 1) (Subgroup.inclusion (jacquetCell F B μ).le n) :
        ℂˣ) : ℂ)⁻¹ = _
    rw [entrywiseCharacter_eq_standardCharacter, standardCharacter_apply]
    rfl
  have h1 : Continuous fun n : B.reverse.unipotentSubgroup F.Carrier =>
      ω ((standard F B).eval (leviAction F B π s) f
        ((long F B)⁻¹ * (n : GeneralLinear (m + 1) F.Carrier))) :=
    ((hloc.comp ω).comp_continuous (continuous_const.mul continuous_subtype_val)).continuous
  have hval : Continuous fun n : B.reverse.unipotentSubgroup F.Carrier =>
      ((n : GeneralLinear (m + 1) F.Carrier) : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier) :=
    Units.continuous_val.comp continuous_subtype_val
  have h2 : Continuous fun n : B.reverse.unipotentSubgroup F.Carrier =>
      (ψ.complex (∑ i : Fin m, ((n : GeneralLinear (m + 1) F.Carrier) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier) i.castSucc i.succ))⁻¹ := by
    refine (ψ.continuous_complex.comp (continuous_finsetSum _ fun i _ =>
      hval.matrix_elem i.castSucc i.succ)).inv₀ fun n h => ?_
    have h' := congrArg norm h
    simp only [Function.comp_apply, ψ.norm_complex, norm_zero] at h'
    exact one_ne_zero h'
  have hmeas : AEStronglyMeasurable (fun n : B.reverse.unipotentSubgroup F.Carrier =>
      ω ((standard F B).eval (leviAction F B π s) f
        ((long F B)⁻¹ * (n : GeneralLinear (m + 1) F.Carrier))) *
        (ψ.complex (∑ i : Fin m, ((n : GeneralLinear (m + 1) F.Carrier) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier) i.castSucc i.succ))⁻¹) ν :=
    (h1.mul h2).aestronglyMeasurable
  rw [hfun]
  refine hGint.mono' hmeas (Filter.Eventually.of_forall fun n => ?_)
  have hn : (n : GeneralLinear (m + 1) F.Carrier) ∈ inversionUnipotent F.Carrier
      (B.blockPermutation (Fin.revPerm : Equiv.Perm (Fin B.length))⁻¹) :=
    (reverse_unipotentSubgroup_eq F B).le n.2
  rw [norm_mul, norm_inv, ψ.norm_complex, inv_one, mul_one]
  exact norm_eval_long_le F B π s f ω D C hC0 hC ⟨n, hn⟩

/-- **Ordinary convergence of the block Jacquet integral.** For irreducible tempered blocks
and a Levi Whittaker functional `ω`, there is one bound `c` such that for every `s` with
`Re(s_i - s_j) > c` whenever `i < j`, the Jacquet integrand of every section of the induced
representation is integrable on the reversed block radical. -/
theorem exists_integrable_jacquet {N : ℕ} (B : BlockShape N)
    [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]
    (π : Blocks.{u, v} F.canonicalTopologicalData B) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation) :
    ∃ c : ℝ, ∀ s : Fin B.length → ℂ, (∀ i j, i < j → c < (s i - s j).re) →
      ∀ f : (standard F B).sections (leviAction F B π s),
        Integrable ((jacquetCell F B μ).integrand (entrywiseCharacter ψ.complex N)
          (standard F B) (leviAction F B π s) ω f) (jacquetCell F B μ).μ := by
  cases N with
  | zero =>
    refine ⟨0, fun s _ f => ?_⟩
    let ν : Measure (B.reverse.unipotentSubgroup F.Carrier) := (jacquetCell F B μ).μ
    have hν : ν.IsHaarMeasure := (jacquetCell F B μ).haar
    have hsub : Subsingleton (B.reverse.unipotentSubgroup F.Carrier) :=
      ⟨fun a b => Subtype.ext (Units.ext (Subsingleton.elim _ _))⟩
    have hfinμ : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
    set g := (jacquetCell F B μ).integrand (entrywiseCharacter ψ.complex 0) (standard F B)
      (leviAction F B π s) ω f with hgdef
    have hg : g = fun _ => g 1 := funext fun n => congrArg g (Subsingleton.elim n 1)
    rw [hg]
    exact integrable_const (μ := ν) (g 1)
  | succ m => exact exists_integrable_jacquet_succ F B π ψ μ ω hπ hω

end Assembly

end Langlands.Endoscopy.GenericIntertwining.BlockModels
