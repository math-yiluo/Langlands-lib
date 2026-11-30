import Langlands.Global.ArthurNormOneFamilyEstimateProof
import Langlands.Global.ArthurTruncationL2Reduction
import Langlands.Global.ArthurTruncationSelfAdjointProof
import Langlands.Global.AdelicFiniteVolumeProof

/-! # Square integrability uniform in the input family and truncation parameter -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions AdelicSiegelFactors RepresentationGrowth

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d e N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (atlas : NormOneLieAtlas F G hsmooth e)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "Q₁" => NormOneRationalQuotient F G
local notation "H" => adelicSourceNorm F G rho

set_option maxHeartbeats 800000 in
include hν in
/-- A smooth finite-level family with uniform weighted derivative bounds has a common
square-integrability bound for regular truncation parameters with bounded simple-root
evaluations. -/
theorem exists_normOneTruncationFamilyUniformL2BoundOn {Ω : Type v}
    (φ : Ω → A₁ → ℂ) (μ₁ : Measure A₁) (hμ₁ : μ₁.IsHaarMeasure)
    (hN : 0 < N) (hClosed : IsClosedSubgroup rho)
    {K₀ : Subgroup (FiniteAdelicGroupPoints F G)} (hc : IsCompact (K₀ : Set (FiniteAdelicGroupPoints F G)))
    (ho : IsOpen (K₀ : Set (FiniteAdelicGroupPoints F G)))
    (hcr : ∀ member, IsNormOneCr atlas ∞ K₀ hc (φ member))
    (p : ℝ) (hder : ∀ X : NormOneDifferentialWord e, ∃ B : ℝ, 0 ≤ B ∧
      ∀ member y, ‖normOneDifferential atlas X (φ member) y‖ ≤ B * H y ^ p) :
    let μQ := LeftCosetSpace.discreteQuotientMeasure Γ₁ (isDiscrete_rationalNormOneSubgroup F G) μ₁
    let Λ (Tp : V T) (member : Ω) (q : Q₁) := normOneTruncation hG hi D hK hρ Tp (φ member) q.out
    ∃ c : ℝ, ∀ U : Set (V T),
      (∀ β ∈ simpleFinset ν hG hi, BddAbove ((fun Tp => |eval T β Tp|) '' U)) →
      (∀ Tp ∈ U, ∀ β ∈ simpleRelativeRoots i ν, c < eval T β Tp) →
      ∃ B : ℝ, ∀ Tp ∈ U, ∀ member,
        MemLp (Λ Tp member) 2 μQ ∧ ∫ q, ‖Λ Tp member q‖ ^ 2 ∂μQ ≤ B := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨cEst, hFam⟩ := exists_isNormOneFamilyEstimate_on.{u, v} hG hi hν D hK hρ atlas rho hN hClosed
  obtain ⟨cAdj, hAdj⟩ := truncationSelfAdjoint F G T i ν hG hi hν D K hK hρ
  refine ⟨max cEst cAdj, fun U hU hReg => ?_⟩
  let := atlas.chartedSpace
  let Λ (Tp : V T) (member : Ω) := normOneTruncation hG hi D hK hρ Tp (φ member)
  have hcont (member : Ω) : Continuous (φ member) := continuous_of_isNormOneCr atlas ho (hcr member)
  have hloc (Tp : V T) (hTp : Tp ∈ U) (member : Ω) :=
    normOneTruncation_locallyBounded hG hi D hK hρ Tp
      (fun f hf => ((hAdj Tp fun β hβ => (le_max_right _ _).trans_lt (hReg Tp hTp β hβ)).1 f hf).1)
      (hcont member).measurable (fun C hC => by
        obtain ⟨M, hM⟩ := (hC.image (hcont member).norm).bddAbove
        exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩)
      (fun delta hdelta y => (hcr member).1 ⟨delta, hdelta⟩ y)
  choose Bword hBword0 hBword using hder
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_le_adelicSourceNorm (F := F) (G := G) rho hN
  obtain ⟨C, T₁, hC, hcover⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  let n₀ : ℕ := ⌈p⌉₊ + 1
  have hpn₀ : p - (n₀ : ℝ) ≤ 0 := by
    have := Nat.le_ceil p
    simp only [n₀, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨r, ops, B, -, -, hEst⟩ := hFam U hU C hC T₁ 1 n₀ one_pos (Nat.succ_pos _) K₀ hc ho
  let M : ℝ := (∑ X ∈ ops, Bword X) * c₀ ^ (p - (n₀ : ℝ))
  have hM : 0 ≤ M :=
    mul_nonneg (Finset.sum_nonneg fun X _ => hBword0 X) (Real.rpow_nonneg hc₀.le _)
  have hsup (member : Ω) : (⨆ y : A₁, ENNReal.ofReal (H y ^ (-(n₀ : ℝ))) *
      ∑ X ∈ ops, ENNReal.ofReal ‖normOneDifferential atlas X (φ member) y‖) ≤ ENNReal.ofReal M := by
    refine iSup_le fun y => ?_
    have hy : 0 < H y := hc₀.trans_le (hc₀le y)
    have hterm (X : NormOneDifferentialWord e) :
        ENNReal.ofReal (H y ^ (-(n₀ : ℝ))) *
          ENNReal.ofReal ‖normOneDifferential atlas X (φ member) y‖ ≤
        ENNReal.ofReal (Bword X * c₀ ^ (p - (n₀ : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ H y ^ (-(n₀ : ℝ)) * (Bword X * H y ^ p) :=
          mul_le_mul_of_nonneg_left (hBword X member y) (Real.rpow_nonneg hy.le _)
        _ = Bword X * H y ^ (p - (n₀ : ℝ)) := by
          rw [Real.rpow_sub hy, div_eq_mul_inv, ← Real.rpow_neg hy.le]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc₀ (hc₀le y) hpn₀) (hBword0 X)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun X _ => hterm X).trans_eq ?_
    unfold M
    rw [← ENNReal.ofReal_sum_of_nonneg fun X _ => mul_nonneg (hBword0 X) (Real.rpow_nonneg hc₀.le _),
      Finset.sum_mul]
  let M₀ : ℝ := (B : ℝ) * M / c₀
  have hSiegel (Tp : V T) (hTp : Tp ∈ U) (member : Ω) (y : A₁)
      (hy : (y : A) ∈ siegelSet hi hK hρ C (simpleFinset ν hG hi) T₁) : ‖Λ Tp member y‖ ≤ M₀ := by
    have hcr' : ∀ _ : PUnit.{v + 1}, IsNormOneCr atlas r K₀ hc (φ member) := fun _ =>
      ⟨(hcr member).1, (hcr member).2.1, fun g => ((hcr member).2.2 g).of_le (by exact_mod_cast le_top)⟩
    have hTp' : ∀ β ∈ simpleRelativeRoots i ν, cEst < eval T β Tp :=
      fun β hβ => (le_max_left _ _).trans_lt (hReg Tp hTp β hβ)
    obtain ⟨-, hineq⟩ := hEst Tp hTp hTp' PUnit.{v + 1} (Measure.dirac PUnit.unit)
      (fun _ => φ member) hcr' ((hcont member).measurable.comp measurable_snd) y hy
    simp only [lintegral_dirac, Nat.cast_one, Real.rpow_one] at hineq
    have h := hineq.trans (mul_le_mul' le_rfl (hsup member))
    rw [← ENNReal.ofReal_mul (le_trans hc₀.le (hc₀le y)), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul B.coe_nonneg] at h
    have hb := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg B.coe_nonneg hM)).mp h
    apply (le_div_iff₀' hc₀).mpr
    exact (mul_le_mul_of_nonneg_right (hc₀le y) (norm_nonneg _)).trans hb
  have hbound (Tp : V T) (hTp : Tp ∈ U) (member : Ω) (g : A₁) : ‖Λ Tp member g‖ ≤ M₀ := by
    let Δ := simpleFinset ν hG hi
    have hcov := hcover Δ (Finset.mem_powerset.mpr (subset_refl Δ))
    have hg : (g : A) ∈
        (parabolicRationalImage (Standard.parabolicHom i ν (Δ : Set (characterLattice T))) : Set A) *
          siegelSet hi hK hρ C Δ T₁ := hcov.symm ▸ mem_univ _
    obtain ⟨a, ha, y, hy, hay⟩ := Set.mem_mul.mp hg
    have haΓ : a ∈ Γ := by
      obtain ⟨b, -, rfl⟩ := ha
      exact b.2
    have ha₁ : a ∈ A₁ := rationalSubgroup_le_normOneSubgroup F G haΓ
    have hy₁ : y ∈ A₁ := ((A₁).mul_mem_cancel_left ha₁).mp (hay.symm ▸ g.2)
    let a₁ : A₁ := ⟨a, ha₁⟩
    have haΓ₁ : a₁ ∈ Γ₁ := by
      obtain ⟨delta, hdelta⟩ := haΓ
      exact ⟨delta, Subtype.ext hdelta⟩
    have hg₁ : a₁ * (⟨y, hy₁⟩ : A₁) = g := Subtype.ext hay
    change ‖normOneTruncation hG hi D hK hρ Tp (φ member) g‖ ≤ M₀
    rw [← hg₁, (hloc Tp hTp member).2.2 a₁ haΓ₁]
    exact hSiegel Tp hTp member ⟨y, hy₁⟩ hy
  let μQ := LeftCosetSpace.discreteQuotientMeasure Γ₁ (isDiscrete_rationalNormOneSubgroup F G) μ₁
  let : LocallyCompactSpace A₁ := (isClosed_normOneSubgroup F G).locallyCompactSpace
  let : μ₁.IsHaarMeasure := hμ₁
  let : IsFiniteMeasure (normOneRationalQuotientHaarMeasure F G) :=
    isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  let c := Measure.haarScalarFactor μ₁ (Measure.haar : Measure A₁)
  have hμQ : μQ = c • normOneRationalQuotientHaarMeasure F G := by
    change LeftCosetSpace.discreteQuotientMeasure Γ₁ (isDiscrete_rationalNormOneSubgroup F G) μ₁ = _
    conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ₁ (Measure.haar : Measure A₁)]
    simp only [normOneRationalQuotientHaarMeasure, LeftCosetSpace.haarQuotientMeasure,
      LeftCosetSpace.discreteQuotientMeasure, LeftCosetSpace.quotientMeasure, Measure.restrict_smul,
      Measure.map_smul _ (LeftCosetSpace.measurable_mk _).aemeasurable, c]
  let : IsFiniteMeasure μQ := hμQ ▸ inferInstance
  refine ⟨μQ.real univ * M₀ ^ 2, fun Tp hTp member => ?_⟩
  let f (q : Q₁) := Λ Tp member q.out
  have hf : Measurable f :=
    LeftCosetSpace.measurable_out_of_invariant_complex Γ₁ (hloc Tp hTp member).1 (hloc Tp hTp member).2.2
  have hLp : MemLp f 2 μQ := MemLp.of_bound hf.aestronglyMeasurable M₀
    (Filter.Eventually.of_forall fun q => hbound Tp hTp member q.out)
  refine ⟨hLp, ?_⟩
  calc
    ∫ q, ‖f q‖ ^ 2 ∂μQ ≤ ∫ _ : Q₁, M₀ ^ 2 ∂μQ :=
      integral_mono (hLp.integrable_norm_pow' (p := 2)) (integrable_const _) fun q =>
        pow_le_pow_left₀ (norm_nonneg _) (hbound Tp hTp member q.out) _
    _ = _ := by rw [integral_const, smul_eq_mul]

end Langlands.Global.ArthurTruncation
