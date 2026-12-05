import Langlands.Covering.KazhdanPatterson.KPComparisonCentering
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCentralModulus
import Langlands.Covering.KazhdanPatterson.KPTensorRealizations
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.KPComparisonJacquetNormObstruction

/-! # The centered comparison word: tensor realizations and unitary central characters -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

omit [NeZero n] in
/-- The uniformizer has normalized absolute value below one. -/
theorem residueNormalizedAbsoluteValue_uniformizerUnit_lt_one :
    LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ)) : F) < 1 := by
  let L := LocalFieldData.ofInstances F
  have hcard : (1 : ℝ) < (L.residueCardinality : ℝ) := by
    exact_mod_cast L.residueCardinality_gt_one
  have hπabs : L.normalizedAbs (L.uniformizerUnit : F) < 1 := by
    rw [L.uniformizerUnit_val, L.normalizedAbs_uniformizer, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ hcard
  have hπ : LocalField.residueNormalizedAbsoluteValue F (L.uniformizerUnit : F) =
      L.normalizedAbs (L.uniformizerUnit : F) := by
    have ho : FML.ord F (L.uniformizerUnit : F) = (L.ord (L.uniformizerUnit : F) : WithTop ℤ) :=
      FML.ord_of_ne_zero F L.uniformizerUnit.ne_zero
    rw [L.normalizedAbs_of_ne_zero L.uniformizerUnit.ne_zero]
    exact LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ho
  rw [hπ]
  exact hπabs

/-- The central character `z ↦ |det z| ^ x · χ z` of the twist `ρ ν ^ x` of a representation with
central character `χ`. -/
def kpLineTwistCentralCharacter {r : ℕ} (x : ℝ)
    (χ : Subgroup.center ((GG) r).Extension →* ℂˣ) : Subgroup.center ((GG) r).Extension →* ℂˣ :=
  (kpRealPowerCharacter (projection ((GG) r)) x).comp (Subgroup.center _).subtype * χ

omit [NeZero n] in
theorem coe_kpLineTwistCentralCharacter {r : ℕ} (x : ℝ)
    (χ : Subgroup.center ((GG) r).Extension →* ℂˣ) (z : Subgroup.center ((GG) r).Extension) :
    (kpLineTwistCentralCharacter H hn hA c hc ψ x χ z : ℂ) =
      (((LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^ x : ℝ) : ℂ) * (χ z : ℂ) := by
  rw [kpLineTwistCentralCharacter, MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply,
    coe_kpRealPowerCharacter]
  rfl

omit [NeZero n] in
/-- If `ρ` has central character `χ`, then `ρ ν ^ x` has central character
`kpLineTwistCentralCharacter x χ`. -/
theorem kpLineTwist_hasCentralCharacter {r : ℕ} (x : ℝ) (ρ : KPFamilyRep (KK) H c ε D r)
    (χ : Subgroup.center ((GG) r).Extension →* ℂˣ)
    (hχ : letI := (D r).topology; ρ.obj.HasCentralCharacter χ) :
    letI := (D r).topology
    (kpLineTwist H hn hA c hc ψ ε D x ρ).obj.HasCentralCharacter
      (kpLineTwistCentralCharacter H hn hA c hc ψ x χ) := by
  intro z v
  let v' : ρ.obj := v
  rw [kpLineTwist_representation H hn hA c hc ψ ε D x ρ _ v', hχ z v', smul_smul,
    coe_kpLineTwistCentralCharacter]
  rfl

omit [NeZero n] in
/-- If `‖χ z‖ = |det z| ^ c₀` for all central `z`, then
`‖kpLineTwistCentralCharacter x χ z‖ = |det z| ^ (c₀ + x)`. -/
theorem norm_kpLineTwistCentralCharacter {r : ℕ} (x c₀ : ℝ)
    (χ : Subgroup.center ((GG) r).Extension →* ℂˣ)
    (hχ : ∀ z, ‖(χ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^ c₀)
    (z : Subgroup.center ((GG) r).Extension) :
    ‖(kpLineTwistCentralCharacter H hn hA c hc ψ x χ z : ℂ)‖ =
      (LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^ (c₀ + x) := by
  have hpos : 0 < LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F) :=
    AbsoluteValue.pos _ (Units.ne_zero _)
  rw [coe_kpLineTwistCentralCharacter, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hpos.le _), hχ, ← Real.rpow_add hpos, add_comm]

/-- **Centering a cuspidal line, with the whole central character.** For an irreducible genuine
`ρ` of the Kazhdan–Patterson cover of rank `r > 0` and a real `c₀`, some twist `ρ ν ^ t` has a
central character `χ` with `‖χ z‖ = |det z| ^ c₀` for every central `z`. -/
theorem exists_kpLineTwist_centralCharacter_norm {r : ℕ} (hr : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (c₀ : ℝ) :
    ∃ (t : ℝ) (χ : Subgroup.center ((GG) r).Extension →* ℂˣ),
      (letI := (D r).topology; (kpLineTwist H hn hA c hc ψ ε D t ρ).obj.HasCentralCharacter χ) ∧
      ∀ z, ‖(χ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^ c₀ := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  let : IsTopologicalGroup ((GG) r).Extension := (D r).isTopologicalGroup
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover ((GG) r) (D r) ρ.obj hirr
  have hnt : Nontrivial ρ.obj := by
    let : ρ.obj.representation.IsIrreducible := hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ ((GG) r).Extension) ρ.obj.representation.asModule
  have hopen : IsOpen (χ.ker : Set (Subgroup.center ((GG) r).Extension)) :=
    SmoothRep.HasCentralCharacter.isOpen_ker (π := ρ.obj) hχ
  obtain ⟨tu, ⟨u⟩⟩ := exists_kpRealPowerCharacter_unitaryCentralCharacter ((GG) r) (D r) hr hn
    ρ.obj.representation χ hopen hχ
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ.obj)
  have hχn : ∀ z, ‖(χ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^ (-tu) := by
    intro z
    let base := LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F)
    have hbase0 : 0 < base := AbsoluteValue.pos _ (Units.ne_zero _)
    have hu : (u.character z : ℂ) = ((base ^ tu : ℝ) : ℂ) * (χ z : ℂ) := by
      have h1 := u.acts z v
      have h2 : Langlands.twist (kpRealPowerCharacter (projection ((GG) r)) tu)
          ρ.obj.representation (z : ((GG) r).Extension) v =
            (((base ^ tu : ℝ) : ℂ) * (χ z : ℂ)) • v := by
        change (kpRealPowerCharacter (projection ((GG) r)) tu (z : ((GG) r).Extension) : ℂ) •
          ρ.obj.representation (z : ((GG) r).Extension) v = _
        rw [coe_kpRealPowerCharacter, hχ z v, smul_smul]
      rw [h2] at h1
      exact (smul_left_injective ℂ hv h1).symm
    have h1 := u.norm_eq_one z
    rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hbase0.le _)] at h1
    rw [Real.rpow_neg hbase0.le]
    exact eq_inv_of_mul_eq_one_right h1
  refine ⟨tu + c₀, kpLineTwistCentralCharacter H hn hA c hc ψ (tu + c₀) χ,
    kpLineTwist_hasCentralCharacter H hn hA c hc ψ ε D (tu + c₀) ρ χ hχ, fun z => ?_⟩
  rw [norm_kpLineTwistCentralCharacter H hn hA c hc ψ (tu + c₀) (-tu) χ hχn z]
  congr 1
  ring

include hH hψ in
/-- The comparison word of an irreducible `ρ` has a metaplectic tensor realization on the uniform
covered Levi with `k + 2` blocks, for the Hilbert-symbol block comparison and some ambient central
character. -/
theorem exists_comparisonWordFamily_tensor {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (s : ℝ) (k : ℕ) (a : ℝ) :
    ∃ (ωτ : Subgroup.center ((GG) ((k + 2) * r)).Extension →* ℂˣ)
      (τ : letI := (D ((k + 2) * r)).topology;
        GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion
          (BlockShape.uniform (k + 2) r h) ((GG) ((k + 2) * r))) ε),
      IsGenuineMetaplecticTensorProduct (BlockShape.uniform (k + 2) r h) n
        ((GG) ((k + 2) * r)) hn (D ((k + 2) * r)) ε
        (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c
        (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (by positivity)
          (BlockShape.uniform (k + 2) r h)) hA
        (fun i => D ((BlockShape.uniform (k + 2) r h).size i)) (by change 0 < k + 2; omega)
        (comparisonWordFamily H hn hA c hc ψ ε D ρ s k a) ωτ τ := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  have hlam : ∀ i, letI := (D r).topology;
      (comparisonWordFamily H hn hA c hc ψ ε D ρ s k a i).obj.IsIrreducible := fun i =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((GG) r)) (projection ((GG) r))
      (D r).continuous_projection (projection_inl ((GG) r)) ε _ ρ).mpr hirr
  exact exists_isGenuineMetaplecticTensorProduct_some_centralCharacter
    (BlockShape.uniform (k + 2) r h) n ((GG) ((k + 2) * r)) hn (D ((k + 2) * r)) ε
    (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (by positivity)
      (BlockShape.uniform (k + 2) r h)) hA
    (fun i => D ((BlockShape.uniform (k + 2) r h).size i)) (by change 0 < k + 2; omega)
    (comparisonWordFamily H hn hA c hc ψ ε D ρ s k a) hlam (by positivity)
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ ((k + 2) * r))
    (fun i => kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ _)

omit [NeZero n] in
/-- **The tensor of the centered comparison word has a unitary central character.** If `ρ` has a
central character of norm `|det| ^ (-(s e))`, where `e` is the mean of the comparison word, then
every metaplectic tensor realization of `comparisonWordFamily ρ s k a` has an ambient central
character of norm one. -/
theorem comparisonWordFamily_tensor_norm_character_eq_one {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (s : ℝ) (k : ℕ) (a : ℝ)
    (χ₀ : Subgroup.center ((GG) r).Extension →* ℂˣ)
    (hχ₀ : letI := (D r).topology; ρ.obj.HasCentralCharacter χ₀)
    (hnorm₀ : ∀ z, ‖(χ₀ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^
        (-(s * reducibilityComparisonMean k a)))
    (mτ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform (k + 2) r h)
        (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c)
      ((GG) ((k + 2) * r)) (MonoidHom.id _) ((BlockShape.uniform (k + 2) r h).leviEmbedding F))
    (ωτ : Subgroup.center ((GG) ((k + 2) * r)).Extension →* ℂˣ)
    (τ : letI := (D ((k + 2) * r)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion
        (BlockShape.uniform (k + 2) r h) ((GG) ((k + 2) * r))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform (k + 2) r h) n
      ((GG) ((k + 2) * r)) hn (D ((k + 2) * r)) ε
      (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c mτ hA
      (fun i => D ((BlockShape.uniform (k + 2) r h).size i)) (by change 0 < k + 2; omega)
      (comparisonWordFamily H hn hA c hc ψ ε D ρ s k a) ωτ τ)
    (z : Subgroup.center ((GG) ((k + 2) * r)).Extension) :
    ‖(ωτ z : ℂ)‖ = 1 := by
  let χ : ∀ i : Fin (k + 2), Subgroup.center ((GG) r).Extension →* ℂˣ := fun i =>
    kpLineTwistCentralCharacter H hn hA c hc ψ (s * reducibilityComparisonWord k a i) χ₀
  let sx : Fin (k + 2) → ℝ := fun i =>
    s * (reducibilityComparisonWord k a i - reducibilityComparisonMean k a)
  have hχ : ∀ i, letI := (D r).topology;
      (comparisonWordFamily H hn hA c hc ψ ε D ρ s k a i).obj.HasCentralCharacter (χ i) := fun i =>
    kpLineTwist_hasCentralCharacter H hn hA c hc ψ ε D _ ρ χ₀ hχ₀
  have hNorm : HasBlockCentralNormExponents (BlockShape.uniform (k + 2) r h)
      (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c χ sx := by
    intro i w
    refine (norm_kpLineTwistCentralCharacter H hn hA c hc ψ
      (s * reducibilityComparisonWord k a i) _ χ₀ hnorm₀ w).trans ?_
    congr 1
    simp only [sx]
    ring
  have hs : ∑ i, ((BlockShape.uniform (k + 2) r h).size i : ℝ) * sx i = 0 := by
    have hsum := sum_reducibilityComparisonWord_centered (k := k) a (Equiv.refl _)
    simp only [Equiv.refl_apply] at hsum
    change ∑ i : Fin (k + 2), (r : ℝ) * (s * (reducibilityComparisonWord k a i -
      reducibilityComparisonMean k a)) = 0
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_zero, mul_zero]
  exact hτ.norm_character_eq_one_of_weighted_sum_eq_zero (BlockShape.uniform (k + 2) r h) n
    ((GG) ((k + 2) * r)) hn (D ((k + 2) * r)) ε
    (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c mτ hA
    (fun i => D ((BlockShape.uniform (k + 2) r h).size i)) (by change 0 < k + 2; omega)
    χ hχ sx hNorm hs z

omit [NeZero n] in
/-- **Block scalars of the centered comparison word.** If `ρ` has a central character `χ₀` of norm
`|det| ^ (-(s e))`, where `e` is the mean of the comparison word, the `n`-th power of the lifted
uniformizer acts on the factor `i` of `comparisonWordFamily ρ s k a` by the scalar of
`kpLineTwistCentralCharacter (s x_i) χ₀`, of norm `b ^ (x_i - e)` with `b = |ϖ ^ (n r)| ^ s`. -/
theorem comparisonWordFamily_coverScalarPower_centeredNorm {r : ℕ}
    (ρ : KPFamilyRep (KK) H c ε D r) (s : ℝ) (k : ℕ) (a : ℝ)
    (χ₀ : Subgroup.center ((GG) r).Extension →* ℂˣ)
    (hχ₀ : letI := (D r).topology; ρ.obj.HasCentralCharacter χ₀)
    (hnorm₀ : ∀ z, ‖(χ₀ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^
        (-(s * reducibilityComparisonMean k a)))
    (i : Fin (k + 2)) :
    letI := (D r).topology
    (∀ v : (comparisonWordFamily H hn hA c hc ψ ε D ρ s k a i).obj,
      (comparisonWordFamily H hn hA c hc ψ ε D ρ s k a i).obj.representation
        (coverScalarPower ((GG) r) n (ϖ)) v =
      (kpLineTwistCentralCharacter H hn hA c hc ψ (s * reducibilityComparisonWord k a i) χ₀
        ⟨coverScalarPower ((GG) r) n (ϖ), coverScalarPower_mem_center ((GG) r) n hA (ϖ)⟩ : ℂ) •
        v) ∧
    ‖(kpLineTwistCentralCharacter H hn hA c hc ψ (s * reducibilityComparisonWord k a i) χ₀
        ⟨coverScalarPower ((GG) r) n (ϖ), coverScalarPower_mem_center ((GG) r) n hA (ϖ)⟩ : ℂ)‖ =
      reducibilityComparisonCenteredNorm k a
        (LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r)) ^ s)
        (reducibilityComparisonWord k a i) := by
  let cs : Subgroup.center ((GG) r).Extension :=
    ⟨coverScalarPower ((GG) r) n (ϖ), coverScalarPower_mem_center ((GG) r) n hA (ϖ)⟩
  refine ⟨fun v => kpLineTwist_hasCentralCharacter H hn hA c hc ψ ε D _ ρ χ₀ hχ₀ cs v, ?_⟩
  have hdet : GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n (ϖ))) =
      (ϖ) ^ (n * r) := by
    rw [projection_coverScalarPower, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      pow_mul]
  have hbase : LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) (cs : ((GG) r).Extension)) : F) =
        LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r)) := by
    change LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n (ϖ))) : F) = _
    rw [hdet, Units.val_pow_eq_pow_val]
  have hpos : 0 ≤ LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r)) :=
    AbsoluteValue.nonneg _ _
  rw [norm_kpLineTwistCentralCharacter H hn hA c hc ψ _ _ χ₀ hnorm₀ cs, hbase,
    reducibilityComparisonCenteredNorm, ← Real.rpow_mul hpos]
  congr 1
  ring

end Langlands.KazhdanPatterson
