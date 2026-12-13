import Langlands.AllFieldBZ.Representation.Classification.WeakBlockCover
import Langlands.Analysis.CountableCellLpProof
import Langlands.Analysis.FiniteNatLatticeSummabilityProof
import Langlands.Representation.MatrixCoefficient.NormRegularityProof

/-! # The weak Jacquet criterion for analytic temperedness -/
noncomputable section
namespace Langlands.AllFieldBZ
open MeasureTheory
open scoped ENNReal
namespace WeakBlock

private theorem scalarCharacter_open_kernel
    {G : Type} [Group G] [TopologicalSpace G]
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (f : H →* G) (hf : Continuous f)
    (χ : H →* ℂˣ) (hρ : IsSmooth ρ)
    (hact : ∀ a v, ρ (f a) v = (χ a : ℂ) • v) :
    IsOpen (χ.ker : Set H) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨K, hK⟩ := hρ v
  apply Subgroup.isOpen_mono (H₁ := K.toSubgroup.comap f) ?_ (K.isOpen.preimage hf)
  intro a ha
  change χ a = 1
  apply Units.ext
  apply smul_left_injective ℂ hv
  change (χ a : ℂ) • v = (1 : ℂ) • v
  rw [← hact, one_smul]
  exact hK ⟨f a, ha⟩

variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData) {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem central (hn : 0 < n) (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)
    (ω : F.Carrierˣ →* ℂˣ) (hnorm : ∀ a, ‖(ω a : ℂ)‖ = 1)
    (hact : ∀ a v, ρ (GeneralLinear.scalar a) v = (ω a : ℂ) • v) :
    letI := T.topology
    IsSmooth ρ → Nonempty (UnitaryCentralCharacter ρ) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro hρ
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨⟨1, by simp, by simp, fun _ _ => Subsingleton.elim _ _⟩⟩
  | inr h =>
    have hbij : Function.Bijective
        (GeneralLinear.scalarToCenter : F.Carrierˣ →*
          Subgroup.center (GeneralLinear n F.Carrier)) := by
      constructor
      · intro a b hab
        exact (GeneralLinear.scalarEmbedding hn).injective
          (congrArg Subtype.val hab)
      · intro z
        have hz := z.property
        simp only [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
        obtain ⟨a, ha⟩ := hz
        exact ⟨a, Subtype.ext ha⟩
    let e : F.Carrierˣ ≃* Subgroup.center (GeneralLinear n F.Carrier) :=
      MulEquiv.ofBijective GeneralLinear.scalarToCenter hbij
    let χ : Subgroup.center (GeneralLinear n F.Carrier) →* ℂˣ :=
      ω.comp e.symm.toMonoidHom
    have hcact : ∀ (z : Subgroup.center (GeneralLinear n F.Carrier)) v,
        ρ z v = (χ z : ℂ) • v := by
      intro z v
      obtain ⟨a, rfl⟩ := e.surjective z
      change ρ (GeneralLinear.scalar a) v = (ω (e.symm (e a)) : ℂ) • v
      rw [e.symm_apply_apply]
      exact hact a v
    exact ⟨{
      character := χ
      isOpen_ker := scalarCharacter_open_kernel ρ
        (Subgroup.center (GeneralLinear n F.Carrier)).subtype
        continuous_subtype_val χ hρ hcact
      norm_eq_one := fun z => hnorm (e.symm z)
      acts := hcact }⟩

set_option maxHeartbeats 800000 in
theorem sufficiency (ρ : Representation ℂ (GeneralLinear (n+1) F.Carrier) V) :
    letI := T.topology
    let G := GeneralLinear (n+1) F.Carrier
    letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
    IsAdmissible ρ → Nonempty (UnitaryCentralCharacter ρ) → Classification.WeakJacquetBounds T ρ →
    ∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure], IsTemperedModCenter ρ μ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (n+1)
  intro G
  let : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
  let : BorelSpace (G ⧸ Subgroup.center G) := ⟨rfl⟩
  intro hadm hc hexp μ _
  obtain ⟨c⟩ := hc
  refine ⟨hadm, c, fun ℓ v ε hε => ?_⟩
  let η : ℝ := ε / (4 * (2 + ε))
  have hη : 0 < η := by positivity
  let P : ℝ := 2 + ε
  have hP : 0 < P := by positivity
  let w : Fin n → ℝ := weight T
  have hw0 : ∀ s, 0 < w s := weight_pos T
  have hw1 : ∀ s, w s < 1 := weight_lt_one T
  let y : Fin n → ℝ := fun s => w s ^ ((1 : ℝ) / 2 - η)
  have hy0 : ∀ s, 0 ≤ y s := fun s => Real.rpow_nonneg (hw0 s).le _
  let x : Fin n → ℝ := fun s => y s ^ P * (w s)⁻¹
  have hx0 : ∀ s, 0 ≤ x s := fun s =>
    mul_nonneg (Real.rpow_nonneg (hy0 s) _) (inv_nonneg.mpr (hw0 s).le)
  have hx1 : ∀ s, x s < 1 := by
    intro s
    have hκ : 0 < ((1 : ℝ) / 2 - η) * P + -1 := by
      have : ((1 : ℝ) / 2 - η) * P + -1 = ε / 4 := by
        simp only [η, P]
        field_simp
        ring
      rw [this]
      positivity
    have hxs : x s = w s ^ (((1 : ℝ) / 2 - η) * P + -1) := by
      simp only [x, y]
      rw [Real.rpow_add (hw0 s), Real.rpow_mul (hw0 s).le, Real.rpow_neg_one]
    rw [hxs]
    exact Real.rpow_lt_one (hw0 s).le (hw1 s) hκ
  have hy (i : Fin n) : Real.sqrt (weight T i) < y i := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_gt (hw0 i) (hw1 i) (sub_lt_self _ hη)
  obtain ⟨E,C,A,hC,hA,hcover,hvol,hbound⟩ := estimates T ρ μ hadm hexp c ℓ v y hy
  let b : (Fin n → ℕ) → ℝ≥0∞ := fun m => ENNReal.ofReal (C * ∏ s, y s ^ m s)
  have hmeas := c.aestronglyMeasurable_coefficientNorm (ℓ : Module.Dual ℂ V) v (hadm.1 v) μ
  have hp0 : ENNReal.ofReal P ≠ 0 := (ENNReal.ofReal_pos.mpr hP).ne'
  refine countableCellLpUpper _ (Fin n → ℕ) μ _ _ hp0 ENNReal.ofReal_ne_top hmeas E hcover b hbound ?_
  have halg (m : Fin n → ℕ) : (C * ∏ i, y i ^ m i) ^ P * (∏ i, w i ^ m i)⁻¹ =
      C ^ P * ∏ i, x i ^ m i := by
    rw [Real.mul_rpow hC (Finset.prod_nonneg fun i _ => pow_nonneg (hy0 i) _),
      ← Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg (hy0 i) _), mul_assoc,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine congrArg (C ^ P * ·) (Finset.prod_congr rfl fun i _ => ?_)
    simp only [x, mul_pow, inv_pow, Real.rpow_pow_comm (hy0 i)]
  have hterm (m : Fin n → ℕ) : b m ^ (ENNReal.ofReal P).toReal * μ (E m) ≤
      ENNReal.ofReal (C ^ P) * A * ENNReal.ofReal (∏ i, x i ^ m i) := by
    rw [ENNReal.toReal_ofReal hP.le]
    have hnn := mul_nonneg hC (Finset.prod_nonneg (s := Finset.univ)
      (f := fun i => y i ^ m i) fun i _ => pow_nonneg (hy0 i) _)
    refine (mul_le_mul_right (hvol m) (b m ^ P)).trans ?_
    apply le_of_eq
    change ENNReal.ofReal _ ^ P * (ENNReal.ofReal ((∏ i, w i ^ m i)⁻¹) * A) = _
    rw [ENNReal.ofReal_rpow_of_nonneg hnn hP.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hnn _), halg,
      ENNReal.ofReal_mul (Real.rpow_nonneg hC _), mul_right_comm]
  have hsum : (∑' m : Fin n → ℕ, ENNReal.ofReal (∏ i, x i ^ m i)) < ⊤ := by
    have h := finiteNatLatticeENNRealSummability (Fin n) x hx0 hx1 0 le_rfl
    simpa only [Real.rpow_eq_pow, Real.rpow_zero, one_mul] using h
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA) hsum

end WeakBlock

namespace Classification

/-- The weak bounds on normalized Jacquet exponents characterize temperedness
modulo the full center over any nonarchimedean local field. -/
theorem glTemperedExponentCriterion : GLTemperedExponentCriterionStatement := by
  intro F T n hn
  let := T.topology
  intro V _ _ ρ ω hadm hnorm hact G
  refine ⟨WeakBlock.necessity T ρ, ?_⟩
  have hc := WeakBlock.central T hn ρ ω hnorm hact hadm.1
  cases n with
  | zero => omega
  | succ n => exact WeakBlock.sufficiency T ρ hadm hc

end Classification
end Langlands.AllFieldBZ
