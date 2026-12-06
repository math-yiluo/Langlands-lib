import Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial
import Langlands.Shimura.PEL.HarrisNormOneBumpTests

/-! # Smooth invariant cutoffs on the Harris norm-one group -/

noncomputable section

open Algebra Filter NumberField Set
open scoped ContDiff Matrix.Norms.Elementwise TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

private theorem isCompact_sublevel_of_homogeneous {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W] (q : W → ℝ)
    (hq : Continuous q) (hq₀ : ∀ x, 0 ≤ q x) (hpos : ∀ x, x ≠ 0 → 0 < q x)
    (hhom : ∀ (t : ℝ) (x : W), q (t • x) = t ^ 2 * q x) (c : ℝ) :
    IsCompact {x | q x ≤ c} := by
  let Q : W × ℝ → ℝ := fun z => q z.1 + z.2 ^ 2
  have hQ : IsCompact {z | Q z = c} := by
    apply isCompact_setOf_eq_of_homogeneous Q ((hq.comp continuous_fst).add
      (continuous_snd.pow 2))
    · intro z hz
      by_cases hx : z.1 = 0
      · have ht : z.2 ≠ 0 := fun h => hz (Prod.ext hx h)
        exact add_pos_of_nonneg_of_pos (hq₀ _) (sq_pos_of_ne_zero ht)
      · exact add_pos_of_pos_of_nonneg (hpos _ hx) (sq_nonneg _)
    · intro t z
      change q (t • z.1) + (t * z.2) ^ 2 = t ^ 2 * Q z
      rw [hhom]
      dsimp [Q]
      ring
  have he : Prod.fst '' {z | Q z = c} = {x | q x ≤ c} := by
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ht, rfl⟩
      change q y + t ^ 2 = c at ht
      exact ht ▸ le_add_of_nonneg_right (sq_nonneg t)
    · intro hx
      change q x ≤ c at hx
      refine ⟨(x, Real.sqrt (c - q x)), ?_, rfl⟩
      change q x + (Real.sqrt (c - q x)) ^ 2 = c
      rw [Real.sq_sqrt (sub_nonneg.mpr hx)]
      ring
  exact he ▸ hQ.image continuous_fst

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
local notation "G₁" => ↥(normOne σ)
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "K∞" => D.archimedeanCentralizer C

private theorem twistTraceForm_nonneg (x : B) : 0 ≤ twistTraceForm D C x := by
  by_cases hx : x = 0
  · simp [hx, twistTraceForm]
  · exact (twistTraceForm_pos D C hx).le

private theorem contDiff_twistTraceForm_comp {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (b : W →ₗ[ℝ] B) :
    ContDiff ℝ ∞ (fun x => twistTraceForm D C (b x)) := by
  let τ := (D.realPositiveKottwitzHom C).val.twist
  let bil := ((LinearMap.mul ℝ B).compr₂ (regularTrace (A := A))).compl₁₂
    (τ.linear.comp b) b
  let T : W →L[ℝ] (W →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp bil).toContinuousLinearMap
  exact T.contDiff.clm_apply contDiff_id

private def harrisCutoffBump (j : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (j : ℝ) + 1
  rOut := (j : ℝ) + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The real bump with inner and outer radii `j + 1` and `j + 2`, evaluated on the
positive twisted trace form of a norm-one point. -/
def harrisNormOneLeftInvariantCutoff (j : ℕ) (g : G₁) : ℝ :=
  harrisCutoffBump j (twistTraceForm D C g.val.realElement)

theorem harrisNormOneLeftInvariantCutoff_mem_Icc (j : ℕ) (g : G₁) :
    harrisNormOneLeftInvariantCutoff D C j g ∈ Icc (0 : ℝ) 1 :=
  ⟨(harrisCutoffBump j).nonneg, (harrisCutoffBump j).le_one⟩

theorem harrisNormOneLeftInvariantCutoff_continuous (j : ℕ) :
    Continuous (harrisNormOneLeftInvariantCutoff D C j) := by
  let b := (D.realMatrixEquiv C).symm.toLinearMap
  have hb := ((harrisCutoffBump j).contDiff.comp
    (contDiff_twistTraceForm_comp D C (W := M) b)).continuous
  refine (hb.comp ((continuous_pointMatrices D C).comp continuous_subtype_val)).congr ?_
  intro g
  change harrisCutoffBump j (twistTraceForm D C ((D.realMatrixEquiv C).symm
    (D.realMatrixEquiv C g.val.realElement))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem harrisNormOneLeftInvariantCutoff_smooth (j : ℕ) :
    IsSmoothOnNormOne σ (fun g => (harrisNormOneLeftInvariantCutoff D C j g : ℂ)) := by
  intro d b g₀
  let f : (Fin d → ℝ) → ℝ := fun x => harrisCutoffBump j (twistTraceForm D C (b.symm x))
  have hf : ContDiff ℝ ∞ f :=
    (harrisCutoffBump j).contDiff.comp (contDiff_twistTraceForm_comp D C b.symm.toLinearMap)
  refine ⟨univ, fun x => (f x : ℂ), isOpen_univ, mem_univ _,
    (Complex.ofRealCLM.contDiff.comp hf).contDiffOn, ?_⟩
  intro g _
  simp [f, harrisNormOneLeftInvariantCutoff]

theorem harrisNormOneLeftInvariantCutoff_hasCompactSupport (j : ℕ) :
    HasCompactSupport (harrisNormOneLeftInvariantCutoff D C j) := by
  let b := (D.realMatrixEquiv C).symm.toLinearMap
  let q : M → ℝ := fun x => twistTraceForm D C (b x)
  let p : G₁ → M := fun g => pointMatrices D C g.val
  let : ProperSpace M := FiniteDimensional.proper ℝ M
  have hp : Topology.IsClosedEmbedding p := isClosedEmbedding_pointMatrices_normOne D C
  let : T2Space G₁ := hp.isEmbedding.t2Space
  have hq : Continuous q := (contDiff_twistTraceForm_comp D C b).continuous
  let r := (harrisCutoffBump j).rOut
  have hK : IsCompact {x : M | q x ≤ r} :=
    isCompact_sublevel_of_homogeneous q hq (fun x => twistTraceForm_nonneg D C (b x))
      (fun x hx => twistTraceForm_pos D C (fun he => hx
        ((D.realMatrixEquiv C).symm.injective (he.trans (map_zero _).symm))))
      (fun t x => by change twistTraceForm D C (b (t • x)) = _
                     rw [map_smul, twistTraceForm_smul]) r
  refine HasCompactSupport.intro (hp.isCompact_preimage hK) fun g hg => ?_
  have hle : r ≤ twistTraceForm D C g.val.realElement := by
    apply le_of_lt
    change ¬q (pointMatrices D C g.val) ≤ r at hg
    change ¬twistTraceForm D C ((D.realMatrixEquiv C).symm
      (D.realMatrixEquiv C g.val.realElement)) ≤ r at hg
    rwa [AlgEquiv.symm_apply_apply, not_le] at hg
  exact (harrisCutoffBump j).zero_of_le_dist (hle.trans (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (twistTraceForm_nonneg D C _)]))

/-- The cutoffs are invariant under left multiplication by the normalized `K_∞`. -/
theorem harrisNormOneLeftInvariantCutoff_left_mul (j : ℕ) (k : G) (hk : k ∈ K∞) (g : G₁) :
    harrisNormOneLeftInvariantCutoff D C j (normalized σ k * g) =
      harrisNormOneLeftInvariantCutoff D C j g := by
  let l := normalized σ k
  have hl := normalized_mem_archimedeanCentralizer D C k hk
  let τ := (D.realPositiveKottwitzHom C).val.twist
  have hτ : τ l.val.realElement * l.val.realElement = (1 : B) := by
    change (D.realPositiveKottwitzHom C).val.twist (l.val.1.1 : B) * (l.val.1.1 : B) = 1
    rw [twist_mul_self_of_mem D C l.val hl, multiplier_eq_one_of_mem D C l.val hl l.property,
      Units.val_one, _root_.map_one]
  apply congrArg (harrisCutoffBump j : ℝ → ℝ)
  change regularTrace (τ (l.val.realElement * g.val.realElement) *
    (l.val.realElement * g.val.realElement)) = regularTrace (τ g.val.realElement * g.val.realElement)
  rw [AlgebraInvolution.apply_mul, mul_assoc (τ g.val.realElement),
    ← mul_assoc (τ l.val.realElement), hτ, one_mul]

/-- At each point, all sufficiently large cutoffs equal one. -/
theorem harrisNormOneLeftInvariantCutoff_eventually_eq_one (g : G₁) :
    ∀ᶠ j : ℕ in atTop, harrisNormOneLeftInvariantCutoff D C j g = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (twistTraceForm D C g.val.realElement)
  refine eventually_atTop.mpr ⟨N, fun j hj => (harrisCutoffBump j).one_of_mem_closedBall ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (twistTraceForm_nonneg D C _)]
  change twistTraceForm D C g.val.realElement ≤ (j : ℝ) + 1
  exact hN.trans ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))

end Langlands.Shimura.KottwitzReal
