import Langlands.HarmonicAnalysis.StableIntegralTransport
import Langlands.Representation.Whittaker.TwoBlockJacquetCovarianceProof
import Langlands.Representation.Shahidi.JacquetRadicalProof
import Langlands.Representation.RankinSelberg.UnipotentUnimodularity

/-! # Upper-unipotent covariance of stabilized scalar Jacquet integrals -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory

universe uF uV

section Lattice

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Every rectangular matrix over a nonarchimedean local field lies in a compact
open additive subgroup: a scaled copy of the integral matrices. -/
theorem matrix_exists_compact_openAddSubgroup {r c : ℕ} (x : Matrix (Fin r) (Fin c) F) :
    ∃ M : OpenAddSubgroup (Matrix (Fin r) (Fin c) F),
      IsCompact (M : Set (Matrix (Fin r) (Fin c) F)) ∧ x ∈ M := by
  classical
  let O := (ValuativeRel.valuation F).integer
  obtain ⟨d, hd, -, hx⟩ := RankinSelberg.common_integer_denominator
    (Finset.univ.image fun q : Fin r × Fin c => x q.1 q.2)
  let P : Set (Matrix (Fin r) (Fin c) F) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => (O : Set F)
  have hP : IsCompact P := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    IsNonarchimedeanLocalField.isCompact_closedBall F 1
  have hPo : IsOpen P := isOpen_set_pi Set.finite_univ fun _ _ =>
    isOpen_set_pi Set.finite_univ fun _ _ => (ValuativeRel.valuation F).isOpen_integer
  have hmem (y : Matrix (Fin r) (Fin c) F) : d • y ∈ P ↔ ∀ i j, d * y i j ∈ O := by
    change (∀ i, i ∈ Set.univ → ∀ j, j ∈ Set.univ → d * y i j ∈ O) ↔ _
    simp
  let M : OpenAddSubgroup (Matrix (Fin r) (Fin c) F) :=
    { carrier := (fun y => d • y) ⁻¹' P
      zero_mem' := by
        change d • (0 : Matrix (Fin r) (Fin c) F) ∈ P
        rw [hmem]
        intro i j
        simp [O.zero_mem]
      add_mem' := by
        intro y w hy hw
        change d • (y + w) ∈ P
        change d • y ∈ P at hy
        change d • w ∈ P at hw
        rw [hmem] at hy hw ⊢
        intro i j
        simpa only [Matrix.add_apply, mul_add] using O.add_mem (hy i j) (hw i j)
      neg_mem' := by
        intro y hy
        change d • (-y) ∈ P
        change d • y ∈ P at hy
        rw [hmem] at hy ⊢
        intro i j
        simpa only [Matrix.neg_apply, mul_neg] using O.neg_mem (hy i j)
      isOpen' := hPo.preimage (continuous_const_smul d) }
  refine ⟨M, ?_, ?_⟩
  · change IsCompact ((Homeomorph.smulOfNeZero d hd) ⁻¹' P)
    exact (Homeomorph.smulOfNeZero d hd).isCompact_preimage.mpr hP
  · change d • x ∈ P
    rw [hmem]
    intro i j
    exact hx _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)

end Lattice

section Radical

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [MeasurableSpace F] [BorelSpace F]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (ψ : UnitaryAdditiveCharacter F) (m n : ℕ) (ℓ : V →ₗ[ℂ] ℂ)

/-- Right translation by an exchanged-radical element `n(y)` multiplies the
stabilized Jacquet integral by the radical character, provided `y` lies in a
compact open additive subgroup. -/
theorem HasJacquetIntegral.rightTranslate_intertwiningUnipotent
    {μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F)} [μ.IsAddRightInvariant]
    {f : GeneralLinear (m + 1 + (n + 1)) F → V} {z : ℂ}
    (hf : HasJacquetIntegral m n ψ ℓ μ f z) (y : Matrix (Fin (n + 1)) (Fin (m + 1)) F)
    (hy : ∃ M : OpenAddSubgroup (Matrix (Fin (n + 1)) (Fin (m + 1)) F),
      IsCompact (M : Set (Matrix (Fin (n + 1)) (Fin (m + 1)) F)) ∧ y ∈ M) :
    HasJacquetIntegral m n ψ ℓ μ
      (fun g => f (g * intertwiningUnipotent (m + 1) (n + 1) F y))
      ((intertwiningCharacter m n ψ (Multiplicative.ofAdd y) : ℂ) * z) := by
  let : MeasurableAdd (Matrix (Fin (n + 1)) (Fin (m + 1)) F) :=
    inferInstanceAs (MeasurableAdd (Fin (n + 1) → Fin (m + 1) → F))
  exact ((HasStableIntegral.comp_add_right hf y hy).smul
    (intertwiningCharacter m n ψ (Multiplicative.ofAdd y) : ℂ)).congr fun x =>
      (jacquetIntegrand_rightTranslate_intertwiningUnipotent ψ m n ℓ f y x).symm

end Radical

section Diagonal

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {m n : ℕ}

/-- The rectangular conjugation `a ↦ h₂⁻¹ a h₁` as an additive homeomorphism. -/
def rectangularConjHomeomorph (h₂ : Langlands.GeneralLinear n F)
    (h₁ : Langlands.GeneralLinear m F) :
    Matrix (Fin n) (Fin m) F ≃ₜ+ Matrix (Fin n) (Fin m) F where
  toFun a := ((h₂⁻¹ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) * a *
    (h₁ : Matrix (Fin m) (Fin m) F)
  invFun a := (h₂ : Matrix (Fin n) (Fin n) F) * a *
    ((h₁⁻¹ : Langlands.GeneralLinear m F) : Matrix (Fin m) (Fin m) F)
  left_inv a := by
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  right_inv a := by
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  map_add' a b := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  continuous_toFun :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  continuous_invFun :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

/-- The additive homeomorphism `rectangularConjHomeomorph` is `rectangularConj` as a
function. -/
theorem coe_rectangularConjHomeomorph [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul F] (h₂ : Langlands.GeneralLinear n F)
    (h₁ : Langlands.GeneralLinear m F) :
    (rectangularConjHomeomorph h₂ h₁ : Matrix (Fin n) (Fin m) F → Matrix (Fin n) (Fin m) F) =
      rectangularConj h₂ h₁ := rfl

end Diagonal

/-- Exchanged unipotent diagonal blocks act on stabilized Jacquet integrals by
the scalar of a left-covariance law of the inducing function. -/
theorem hasJacquetIntegral_exchangedDiagonal (p : ℕ) [Fact p.Prime]
    (F : PadicField.{uF} p) (T : F.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.secondCountableTopology
    letI := T.fieldT2
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (ψ : UnitaryAdditiveCharacter F.Carrier) (m n : ℕ) (ℓ : V →ₗ[ℂ] ℂ)
      (μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)) [μ.IsAddHaarMeasure]
      (u₁ : upperUnipotent (m + 1) F.Carrier)
      (u₂ : upperUnipotent (n + 1) F.Carrier) (w z : ℂ)
      (f : Langlands.GeneralLinear (m + 1 + (n + 1)) F.Carrier → V),
      (∀ g, ℓ (f (blockSum (u₁.val, u₂.val) * g)) = w * ℓ (f g)) →
      HasJacquetIntegral m n ψ ℓ μ f z →
      HasJacquetIntegral m n ψ ℓ μ
        (fun g => f (g * swapRank (m + 1) (n + 1) F.Carrier
          (blockSum (u₂.val, u₁.val)))) (w * z) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.secondCountableTopology
  let := T.fieldT2
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro V _ _ ψ m n ℓ μ _ u₁ u₂ w z f hcov hf
  obtain ⟨hmap, hpt, -⟩ := jacquetDiagonalCovariance p F T V ψ m n ℓ μ u₁ u₂ w f hcov
  let e := rectangularConjHomeomorph (F := F.Carrier) u₂.val u₁.val
  have hfun := coe_rectangularConjHomeomorph (F := F.Carrier) u₂.val u₁.val
  have hemb : MeasurableEmbedding e := by
    rw [hfun]
    exact (rectangularConj u₂.val u₁.val).measurableEmbedding
  have he : MeasurePreserving e μ μ := by
    rw [hfun]
    exact ⟨(rectangularConj u₂.val u₁.val).measurable, hmap⟩
  refine ((HasStableIntegral.comp_continuousAddEquiv hf e hemb he).smul w).congr fun x => ?_
  rw [hpt x, hfun]
  rfl

end Langlands.Shahidi

namespace Langlands.Whittaker

open GeneralLinear HarmonicAnalysis MeasureTheory

universe uF uV

/-- The stabilized two-block scalar Jacquet integral built from factor
Whittaker functionals transforms by the standard character under every
upper-unipotent right translation. -/
theorem twoBlockHasJacquetIntegral_rightTranslate (p : ℕ) [Fact p.Prime]
    (F : PadicField.{uF} p) (a b : ℕ)
    {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ (Langlands.GeneralLinear (a + 1) F.Carrier) V₁)
    (π₂ : Representation ℂ (Langlands.GeneralLinear (b + 1) F.Carrier) V₂) :
    let T := F.canonicalTopologicalData
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.secondCountableTopology
    letI := T.fieldT2
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
      (ℓ₁ : V₁ →ₗ[ℂ] ℂ), ℓ₁ ∈ glFunctionals ψ a π₁ →
      ∀ (ℓ₂ : V₂ →ₗ[ℂ] ℂ), ℓ₂ ∈ glFunctionals ψ b π₂ →
      ∀ (μ : Measure (Matrix (Fin (b + 1)) (Fin (a + 1)) F.Carrier))
        [μ.IsAddHaarMeasure]
        (f : TwoBlockInducedCarrier F a b π₁ π₂)
        (u : GeneralLinear.upperUnipotent (a + 1 + (b + 1)) F.Carrier) (z : ℂ),
        Shahidi.HasJacquetIntegral a b ψ (Shahidi.pairFunctional ℓ₁ ℓ₂) μ
          (twoBlockEval F a b π₁ π₂ f) z →
        Shahidi.HasJacquetIntegral a b ψ (Shahidi.pairFunctional ℓ₁ ℓ₂) μ
          (twoBlockEval F a b π₁ π₂ (twoBlockInduced F a b π₁ π₂ u.val f))
          ((standardCharacter ψ (a + 1 + b) u : ℂ) * z) := by
  intro T
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.secondCountableTopology
  let := T.fieldT2
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := T.generalLinearTopologicalGroup (a + 1 + (b + 1))
  intro ψ ℓ₁ hℓ₁ ℓ₂ hℓ₂ μ _ f u z hf
  obtain ⟨u₁, u₂, y, hu⟩ :=
    upperUnipotent_exchanged_factorization (Nat.succ_pos a) (Nat.succ_pos b) u
  let ℓ := Shahidi.pairFunctional ℓ₁ ℓ₂
  let zc := (standardCharacter ψ a u₁ : ℂ) * (standardCharacter ψ b u₂ : ℂ)
  let d := Shahidi.swapRank (a + 1) (b + 1) F.Carrier (blockSum (u₂.val, u₁.val))
  let fN := twoBlockInduced F a b π₁ π₂
    (Shahidi.intertwiningUnipotent (a + 1) (b + 1) F.Carrier y) f
  have hN : Shahidi.HasJacquetIntegral a b ψ ℓ μ (twoBlockEval F a b π₁ π₂ fN)
      ((Shahidi.intertwiningCharacter a b ψ (Multiplicative.ofAdd y) : ℂ) * z) :=
    Shahidi.HasJacquetIntegral.rightTranslate_intertwiningUnipotent ψ a b ℓ hf y
      (Shahidi.matrix_exists_compact_openAddSubgroup y)
  have hcov := twoBlockInducingWhittakerCovariance p F ψ a b π₁ π₂
    ℓ₁ hℓ₁ ℓ₂ hℓ₂ fN u₁ u₂
  have hd := Shahidi.hasJacquetIntegral_exchangedDiagonal p F T _ ψ a b ℓ μ u₁ u₂ zc _
    (twoBlockEval F a b π₁ π₂ fN) hcov hN
  have hfull :
      (fun g => twoBlockEval F a b π₁ π₂ fN (g * d)) =
        twoBlockEval F a b π₁ π₂ (twoBlockInduced F a b π₁ π₂ u.val f) := by
    funext g
    change twoBlockEval F a b π₁ π₂ f
      ((g * d) * Shahidi.intertwiningUnipotent (a + 1) (b + 1) F.Carrier y) =
        twoBlockEval F a b π₁ π₂ f (g * u.val)
    rw [mul_assoc, ← hu]
  change Shahidi.HasJacquetIntegral a b ψ ℓ μ
    (fun g => twoBlockEval F a b π₁ π₂ fN (g * d)) _ at hd
  rw [hfull] at hd
  convert hd using 1
  rw [← mul_assoc]
  congr 1
  let du : upperUnipotent (a + 1 + (b + 1)) F.Carrier :=
    ⟨d, Shahidi.swapRank_mem_upperUnipotent _ _ _
      (blockSum_mem_upperUnipotent u₂ u₁)⟩
  let ny := Shahidi.intertwiningToUnipotent (a + 1) (b + 1) F.Carrier
    (Multiplicative.ofAdd y)
  have hu' : u = du * ny := Subtype.ext hu
  rw [hu', map_mul, Units.val_mul]
  rw [standardCharacter_exchanged_blockSum]
  rfl

end Langlands.Whittaker
