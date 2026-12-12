import Langlands.Representation.Classification.LocalFieldEssentiallyTemperedProductExponentStatement
import Langlands.Representation.Classification.LocalFieldTemperedProductCells
import Langlands.AllFieldBZ.Representation.Classification.TwoBlockExponentNonUnitarizabilityProof
import Langlands.AllFieldBZ.Representation.Classification.CuspidalProductContragredient
import Langlands.Representation.Classification.TemperedSmoothDualityProof
import Langlands.Representation.Unitary.SquareIntegrableProof

/-! # Common real exponent of an essentially tempered normalized product -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.Classification
namespace TemperedProduct

open GeneralLinear TwoBlockExponentNonUnitarizability
open AllFieldBZ.Classification.CuspidalProductContragredient

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)

section Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {W : Type} [AddCommGroup W] [Module ℂ W]

/-- The compact section and averaged functional produce an exact geometric
coefficient on the whole double coset. -/
private theorem section_coefficient (P : Subgroup G) (σ : Representation ℂ P W)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (e : W) (hne : e ≠ 0)
    (he : e ∈ fixedVectors σ (Induction.conjOpenSubgroup P K 1).toSubgroup)
    (A : P) (c : ℂ) (hA : σ A e = c • e)
    (hfac : ∀ (t : ℕ) (k : K), ∃ q : P, ∃ k' : K, (q : G) ∈ K ∧
      (k : G) * (A : G) ^ t = q * (A : G) ^ t * k') :
    ∃ (ℓ : SmoothDual (Induction.smoothInduced P σ)) (f : Induction.SmoothFunctions P σ)
      (d : ℝ), 0 < d ∧ ∀ t : ℕ, ∀ u ∈ K, ∀ k ∈ K,
        ‖matrixCoefficient (Induction.smoothInduced P σ) ℓ f (u * (A : G) ^ t * k)‖ =
          ‖c‖ ^ t * d := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let ν : Measure G := Measure.haar
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hne
  let f := (Induction.compactDoubleCosetSection P σ K hK 1 e he).val
  have hd : 0 < ν.real (K : Set G) := ENNReal.toReal_pos
    (K.isOpen.measure_pos ν ⟨1, K.one_mem⟩).ne' hK.measure_ne_top
  refine ⟨averageSmoothDual P σ ν K hK φ, f, _, hd, ?_⟩
  intro t u hu k hk
  have hval (r : K) : Induction.eval P σ f ((r : G) * (u * (A : G) ^ t * k)) = c ^ t • e := by
    rw [← mul_assoc, ← mul_assoc, Induction.compactDoubleCosetSection_mul P σ K hK 1 e he ⟨k,hk⟩]
    exact eval_doubleCosetSection_mul_pow P σ K hK e he A c hA hfac t ⟨_, K.mul_mem r.property hu⟩
  change ‖averageFunctional P σ ν K hK φ (Induction.smoothInduced P σ _ f)‖ = _
  rw [averageFunctional_translate P σ ν K hK φ f _ _ hval, map_smul, hφ, smul_eq_mul, mul_one,
    norm_smul, Real.norm_of_nonneg hd.le, norm_pow, mul_comm]

end Section

local instance packedTopology (K : Type) [Field K] [TopologicalSpace K] :
    TopologicalSpace (AllFieldBZ.LocalFieldPackage.ofField K).Carrier := inferInstanceAs (TopologicalSpace K)

section Bound

variable [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
  [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
  (μ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))) [μ.IsHaarMeasure]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem inducing_bound {W : Type} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (B.Levi F) W) (hadm : IsAdmissible τ)
    (ht : IsTemperedModCenter (G := GeneralLinear n F) ((data F).normalizedParabolicInduced B τ) μ)
    (a : Fin B.length → Fˣ) (ha : B.IsWeaklyContracting_allFieldBZ (data F) a)
    (w : ℂˣ) (e : W) (hne : e ≠ 0) (hact : τ (B.blockScalarLevi F a) e = (w : ℂ) • e) :
    ‖(w : ℂ)‖ ≤ 1 := by
  let T := data F
  let htop : IsTopologicalGroup (GeneralLinear n F) := T.generalLinearTopologicalGroup n
  let m := B.blockScalarLevi F a
  let σ : Representation ℂ (B.parabolic F) W :=
    twist (T.parabolicHalfModulus B) (τ.comp (B.leviProjection F))
  have hs : IsAdmissible σ :=
    (isAdmissible_twist_iff (T.parabolicHalfModulus B) _
      (T.isOpen_ker_parabolicHalfModulus B)).mpr
      ((AllFieldBZ.Parabolic.leviInflationAdmissibility _ T B W τ).mpr hadm)
  obtain ⟨H, hH⟩ := hs.1 e
  obtain ⟨O, hO, hOH⟩ := isOpen_induced_iff.mp H.isOpen
  have h1O : (1 : GeneralLinear n F) ∈ O := by
    have h1 : (1 : B.parabolic F) ∈ (H : Set (B.parabolic F)) := H.one_mem
    rw [← hOH] at h1
    exact h1
  obtain ⟨K, hK, hKO, hfac⟩ :=
    B.exists_compactOpenSubgroup_hasBlockIwahoriFactorization_allFieldBZ T (hO.mem_nhds h1O)
  let K : OpenSubgroup (GeneralLinear n F) := K
  have he : e ∈ fixedVectors σ (Induction.conjOpenSubgroup (B.parabolic F) K 1).toSubgroup := by
    rw [fixedVectors, Representation.mem_invariants]
    intro q
    have hq : (q : B.parabolic F) ∈ H := by
      rw [← SetLike.mem_coe, ← hOH]
      apply hKO
      simpa using! Induction.mem_conjOpenSubgroup.mp q.property
    exact hH ⟨q,hq⟩
  let c := (T.leviHalfModulus B m : ℂ) * (w : ℂ)
  have hA : σ (B.leviInParabolic F m) e = c • e := by
    change (T.parabolicHalfModulus B (B.leviInParabolic F m) : ℂ) •
      τ (B.leviProjection F (B.leviInParabolic F m)) e = _
    erw [T.parabolicHalfModulus_section, B.leviProjection_section, hact, smul_smul]
  let hlc : LocallyCompactSpace (GeneralLinear n F) := T.generalLinearLocallyCompactSpace n
  obtain ⟨ℓ, f, d, hd, hc⟩ := section_coefficient (B.parabolic F) σ K hK e hne he
    (B.leviInParabolic F m) c hA
    (AllFieldBZ.Classification.TwoBlockExponentNonUnitarizability.exists_mul_blockScalar_pow
      T B hfac ha)
  have hnorm : ‖c‖ = Real.sqrt (T.leviModulus B m : ℝ≥0) * ‖(w : ℂ)‖ := by
    unfold c
    rw [norm_mul, T.leviHalfModulus_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [Real.coe_sqrt]
  rw [hnorm] at hc
  exact coefficient_bound B μ (Induction.smoothInduced (B.parabolic F) σ) ht K hK m ℓ f _ d
    (norm_pos_iff.mpr (Units.ne_zero _)) hd hc

variable {V : Fin B.length → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))

private theorem product_bound [∀ i, Nontrivial (V i)] (hadm : ∀ i, IsAdmissible (σ i))
    (ht : IsTemperedModCenter (G := GeneralLinear n F) ((data F).normalizedProductInduced B σ) μ)
    (a : Fin B.length → Fˣ) (ha : B.IsWeaklyContracting_allFieldBZ (data F) a)
    (w : Fin B.length → ℂˣ) (hw : ∀ i v, σ i (scalar (a i)) v = (w i : ℂ) • v) :
    (∏ i, ‖(w i : ℂ)‖) ≤ 1 := by
  let htG (m : ℕ) : IsTopologicalGroup (GeneralLinear m F) := (data F).generalLinearTopologicalGroup m
  choose x hx using fun i => exists_ne (0 : V i)
  obtain ⟨ℓ, hℓ⟩ := exists_dual_tprod_eq_one x hx
  have hne : PiTensorProduct.tprod ℂ x ≠ 0 := by
    intro h
    simp [h] at hℓ
  have hprod : ((∏ i, w i : ℂˣ) : ℂ) = ∏ i, (w i : ℂ) := map_prod (Units.coeHom ℂ) w _
  have hact : B.blockTensor σ (B.blockScalarLevi F a) (PiTensorProduct.tprod ℂ x) =
      ((∏ i, w i : ℂˣ) : ℂ) • PiTensorProduct.tprod ℂ x := by
    rw [B.blockTensor_tprod]
    have he : (fun i => σ i (B.blockScalarLevi F a i) (x i)) = fun i => (w i : ℂ) • x i :=
      funext fun i => hw i (x i)
    rw [he, MultilinearMap.map_smul_univ, hprod]
  have hb := inducing_bound B μ (B.blockTensor σ) (FiniteTensor.isAdmissible_external σ hadm)
    ht a ha _ _ hne hact
  rwa [hprod, norm_prod] at hb

set_option maxHeartbeats 600000 in
private theorem product_eq [μ.inv.IsHaarMeasure] [∀ i, Nontrivial (V i)]
    (hadm : ∀ i, IsAdmissible (σ i))
    (ht : IsTemperedModCenter (G := GeneralLinear n F) ((data F).normalizedProductInduced B σ) μ.inv)
    (a : Fin B.length → Fˣ) (ha : B.IsWeaklyContracting_allFieldBZ (data F) a)
    (w : Fin B.length → Fˣ →* ℂˣ) (hw : ∀ i z v, σ i (scalar z) v = (w i z : ℂ) • v) :
    (∏ i, ‖(w i (a i) : ℂ)‖) = 1 := by
  let T := data F
  let htG (m : ℕ) : IsTopologicalGroup (GeneralLinear m F) := T.generalLinearTopologicalGroup m
  have hco (m : ℕ) : ∀ K : OpenSubgroup (GeneralLinear m F), ∃ L : OpenSubgroup (GeneralLinear m F),
      IsCompact (L : Set (GeneralLinear m F)) ∧ L ≤ K := compactOpen_cofinal_allFieldBZ _ T m
  apply le_antisymm (product_bound B μ.inv σ hadm ht a ha _ (fun i => hw i (a i)))
  have hd := IsTemperedModCenter.smoothContragredient_of_inv (hco n) μ ht
  obtain ⟨E⟩ := nonempty_contragredient_productEquiv T B σ hadm
  have ht' := isTemperedModCenter_of_equiv (G := GeneralLinear n F) E μ hd
  have hadm' (i) := isAdmissible_smoothContragredient_of_compact_cofinal (hco _) (σ i) (hadm i)
  have hnt (i) : Nontrivial (SmoothDual (σ i)) := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V i)
    obtain ⟨ℓ,hℓ⟩ := exists_smoothDual_apply_ne_zero_of_compact_cofinal (hco _) (σ i) (hadm i).1 hv
    exact ⟨ℓ, 0, fun h => hℓ (by rw [h]; rfl)⟩
  have hw' (i) (ℓ : SmoothDual (σ i)) : smoothContragredient (σ i) (scalar (a i)) ℓ =
      ((w i (a i))⁻¹ : ℂˣ).val • ℓ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change ℓ.val (σ i (scalar (a i))⁻¹ v) = ((w i (a i))⁻¹ : ℂˣ).val * ℓ.val v
    rw [← map_inv, hw, map_inv, map_smul, smul_eq_mul]
  have hb := product_bound B μ (fun i => smoothContragredient (σ i)) hadm' ht' a ha
    (fun i => (w i (a i))⁻¹) hw'
  simp only [Units.val_inv_eq_inv_val, norm_inv, Finset.prod_inv_distrib] at hb
  exact (inv_le_one_iff₀.mp hb).resolve_left (not_le.mpr <|
    Finset.prod_pos fun i _ => norm_pos_iff.mpr (Units.ne_zero _))

end Bound

private theorem determinantNorm_eq (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) : JacquetLanglands.determinantNorm F n = (data F).determinantNorm n := by
  ext g
  exact (data F).residueNormalizedAbsoluteValue_eq_normalizedAbs (GeneralLinear.determinant g : F)

open JacquetLanglands

/-- A single scalar of absolute value strictly between zero and one detects
whether an essentially square-integrable factor has exponent zero. -/
private theorem scalar_test {W : Type} [AddCommGroup W] [Module ℂ W]
    (hn : 0 < n) (σ : Representation ℂ (GeneralLinear n F) W)
    (hs : IsEssentiallySquareIntegrable σ) (u : Fˣ)
    (hu : (data F).normalizedAbs (u : F) < 1) :
    ∃ w : Fˣ →* ℂˣ, (∀ z v, σ (scalar z) v = (w z : ℂ) • v) ∧
      (‖(w u : ℂ)‖ = 1 → IsSquareIntegrable σ) := by
  let T := data F
  obtain ⟨s,hs⟩ := hs
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F n
  obtain ⟨-, c, -⟩ := hs μ
  let χ : GeneralLinear n F →* ℂˣ := T.determinantPowerCharacter n s
  refine ⟨(χ.comp scalar) * (c.character.comp scalarToCenter), ?_, ?_⟩
  · intro z v
    have he : twist χ (realPowerTwist (determinantNorm F n) (-s) σ) = σ := by
      have h := realPowerTwist_cancel_neg (determinantNorm F n) s σ
      rw [determinantNorm_eq F n] at h ⊢
      exact h
    have ha := congrArg (fun ρ : Representation ℂ (GeneralLinear n F) W =>
      ρ (scalar z) v) he.symm
    refine ha.trans ?_
    change (χ (scalar z) : ℂ) • realPowerTwist _ _ σ (scalarToCenter z).val v =
      ((χ (scalar z) : ℂ) * (c.character (scalarToCenter z) : ℂ)) • v
    rw [c.acts, smul_smul]
  · intro hw
    change ‖(χ (scalar u) : ℂ) * (c.character (scalarToCenter u) : ℂ)‖ = 1 at hw
    rw [norm_mul, c.norm_eq_one, mul_one] at hw
    have he : T.normalizedAbs (u : F) ^ ((n : ℝ) * s) = T.normalizedAbs (u : F) ^ (0 : ℝ) :=
      (T.norm_determinantPowerCharacter_scalar n s u).symm.trans (hw.trans (Real.rpow_zero _).symm)
    have he' := (Real.strictAnti_rpow_of_base_lt_one (T.normalizedAbs_pos (Units.ne_zero u)) hu).injective he
    have hs0 : s = 0 := (mul_eq_zero.mp he').resolve_left (by positivity)
    simpa only [hs0, neg_zero, realPowerTwist_zero] using hs

/-- Comparing consecutive initial segments isolates each individual norm. -/
private theorem prefix_test (u : Fˣ) (hu : (data F).normalizedAbs (u : F) < 1)
    (w : Fin B.length → Fˣ →* ℂˣ)
    (hw : ∀ a : Fin B.length → Fˣ, B.IsWeaklyContracting_allFieldBZ (data F) a →
      (∏ i, ‖(w i (a i) : ℂ)‖) = 1) (i : Fin B.length) : ‖(w i u : ℂ)‖ = 1 := by
  let a (k : ℕ) (j : Fin B.length) := if j.val < k then u else 1
  have hp (k : ℕ) : (∏ j, ‖(w j (a k j) : ℂ)‖) = 1 := by
    apply hw
    intro j l hjl
    change (data F).normalizedAbs ((a k j * (a k l)⁻¹ : Fˣ) : F) ≤ 1
    change j.val < l.val at hjl
    by_cases h : l.val < k
    · simp only [a, ite_eq_left h, ite_eq_left (lt_trans hjl h), mul_inv_cancel, Units.val_one]
      exact (data F).normalizedAbs_one.le
    by_cases hj : j.val < k
    · simpa only [a, ite_eq_right h, ite_eq_left hj, inv_one, mul_one] using! hu.le
    · simp only [a, ite_eq_right h, ite_eq_right hj, inv_one, mul_one, Units.val_one]
      exact (data F).normalizedAbs_one.le
  have he (j : Fin B.length) : ‖(w j (a (i.val + 1) j) : ℂ)‖ =
      ‖(w j (a i.val j) : ℂ)‖ * (if j = i then ‖(w i u : ℂ)‖ else 1) := by
    by_cases h : j = i
    · subst j
      simp [a]
    · have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [a, hlt, h]
  have h := hp (i.val + 1)
  simp_rw [he] at h
  simpa only [Finset.prod_mul_distrib, hp, one_mul, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using h

end TemperedProduct

open TemperedProduct GeneralLinear JacquetLanglands
open AllFieldBZ.Classification.CuspidalProductContragredient

set_option maxHeartbeats 800000 in
/-- The real twist making the product tempered makes all its essentially
square-integrable factors square-integrable. -/
theorem localFieldEssentiallyTemperedProductExponent :
    LocalFieldEssentiallyTemperedProductExponentStatement := by
  intro F _ _ _ _ n B V _ _ ρ W _ _ π T Q hρ _ hπ E
  let : MeasurableSpace Q := borel Q
  obtain ⟨E⟩ := E
  let htG (m : ℕ) : IsTopologicalGroup (GeneralLinear m F) := T.generalLinearTopologicalGroup m
  let hlc : LocallyCompactSpace (GeneralLinear n F) := T.generalLinearLocallyCompactSpace n
  have hb : BorelSpace Q := ⟨rfl⟩
  let μ : Measure Q := centralQuotientHaar (F := F) (ι := Fin n)
  have hi : μ.inv.IsHaarMeasure := Measure.isHaarMeasure_inv_of_isMulRightInvariant μ
  obtain ⟨d⟩ := hπ μ.inv
  refine ⟨d.exponent, ?_⟩
  let t := -d.exponent
  let σ := fun i => realPowerTwist (determinantNorm F (B.size i)) t (ρ i)
  have hσ (i) : IsEssentiallySquareIntegrable (σ i) := (hρ i).2.realPowerTwist _
  have hn (i) : Nontrivial (V i) := by
    let := (hρ i).1
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (B.size i) F)) (ρ i).asModule
  have ht : IsTemperedModCenter (G := GeneralLinear n F) (T.normalizedProductInduced B σ) μ.inv := by
    have ht := (d.ofEquiv E).tempered
    change IsTemperedModCenter (G := GeneralLinear n F)
      (realPowerTwist (determinantNorm F n) t (T.normalizedProductInduced B ρ)) μ.inv at ht
    rw [determinantNorm_eq F n] at ht
    obtain ⟨e⟩ := nonempty_twist_productEquiv T B t ρ
    have he : σ = fun i => twist (T.determinantPowerCharacter (B.size i) t) (ρ i) := by
      funext i
      unfold σ
      rw [determinantNorm_eq F (B.size i)]
      rfl
    erw [he]
    exact isTemperedModCenter_of_equiv (G := GeneralLinear n F) e μ.inv ht
  let u : Fˣ := T.uniformizerUnit
  have hu : T.normalizedAbs (u : F) < 1 := by
    rw [T.uniformizerUnit_val, T.normalizedAbs_uniformizer, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast T.residueCardinality_gt_one)
  choose w hw hsq using fun i => scalar_test (B.positive i) (σ i) (hσ i) u hu
  intro i
  exact hsq i (prefix_test B u hu w (fun a ha =>
    product_eq B μ σ (fun j => (hσ j).isAdmissible) ht a ha w hw) i)

end Langlands.Classification
