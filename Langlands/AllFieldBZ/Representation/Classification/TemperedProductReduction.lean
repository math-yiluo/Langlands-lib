import Langlands.AllFieldBZ.Representation.Classification.TemperedProductBounds
import Langlands.AllFieldBZ.Group.GL.CentralQuotientTopologyProof
import Langlands.AllFieldBZ.Representation.Parabolic.NormalizedAdmissibilityProof
import Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof

/-! # From the weak Jacquet criterion to preservation of analytic temperedness -/

noncomputable section

namespace Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData

variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData)
variable {n : ℕ} (B : GeneralLinear.BlockShape n)

/-- A scalar character of the inducing Levi representation on the constant block
scalars is the scalar character of its normalized parabolic induction. -/
theorem hasScalarCharacter_normalizedParabolicInduced {V : Type} [AddCommGroup V]
    [Module ℂ V] {σ : Representation ℂ (B.Levi F.Carrier) V} {ω : F.Carrierˣ →* ℂˣ}
    (h : Langlands.Classification.HasScalarCharacter σ (B.scalarLevi F.Carrier) ω) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    Langlands.Classification.HasScalarCharacter (T.normalizedParabolicInduced B σ)
      GeneralLinear.scalar ω := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro a f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hx : x * GeneralLinear.scalar a =
      ((B.scalarParabolic F.Carrier a : B.parabolic F.Carrier) : GeneralLinear n F.Carrier) *
        x := by
    rw [B.coe_scalarParabolic]
    exact (Matrix.GeneralLinearGroup.scalar_commute a x).symm
  change Induction.eval (B.parabolic F.Carrier)
      (twist (T.parabolicHalfModulus B) (σ.comp (B.leviProjection F.Carrier))) f
      (x * GeneralLinear.scalar a) =
    (ω a : ℂ) • Induction.eval (B.parabolic F.Carrier)
      (twist (T.parabolicHalfModulus B) (σ.comp (B.leviProjection F.Carrier))) f x
  rw [hx, T.normalizedParabolicInduced_covariant B σ f, B.leviProjection_scalarParabolic,
    show T.leviModulus B (B.scalarLevi F.Carrier a) = 1 from T.leviModulus_scalar B a,
    Units.val_one, NNReal.sqrt_one, NNReal.coe_one,
    Complex.ofReal_one, one_smul]
  exact h a _

/-- If each block factor `σ i` has scalar character `c i`, then
`i(σ_1, …, σ_r)` has scalar character `∏ i, c i`. -/
theorem hasScalarCharacter_normalizedProductInduced {V : Fin B.length → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i)}
    {c : Fin B.length → (F.Carrierˣ →* ℂˣ)}
    (h : ∀ i, Langlands.Classification.HasScalarCharacter (σ i) GeneralLinear.scalar (c i)) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    Langlands.Classification.HasScalarCharacter (T.normalizedProductInduced B σ)
      GeneralLinear.scalar (∏ i, c i) :=
  T.hasScalarCharacter_normalizedParabolicInduced B
    (GeneralLinear.BlockShape.hasScalarCharacter_blockTensor h)

end Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData

namespace Langlands.AllFieldBZ.Classification

open MeasureTheory

/-- Weak Jacquet bounds for admissible representations with unitary scalar
character suffice to test preservation of analytic temperedness. -/
def TemperedProductReductionStatement : Prop :=
  GLTemperedExponentCriterionStatement →
  ∀ (F : LocalFieldPackage.{0}) (T : F.TopologicalData) (n : ℕ), 0 < n →
    ∀ (B : GeneralLinear.BlockShape n) (V : Fin B.length → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i)),
      letI := T.topology
      (∀ i, let G := GeneralLinear (B.size i) F.Carrier
            letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
            ∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
              IsTemperedModCenter (σ i) μ) →
      let G := GeneralLinear n F.Carrier
      letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
      ∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
        IsTemperedModCenter (T.normalizedProductInduced B σ) μ

/-- The normalized product has unitary scalar action and inherits the weak
bounds from the factors, so the criterion applies in the reverse direction. -/
theorem temperedProductReduction : TemperedProductReductionStatement := by
  intro criterion F T n hn B V _ _ σ
  let := T.topology
  intro h
  have hfac : ∀ i, IsAdmissible (σ i) ∧ ∃ c : F.Carrierˣ →* ℂˣ,
      (∀ a, ‖(c a : ℂ)‖ = 1) ∧ Langlands.Classification.HasScalarCharacter
        (σ i) GeneralLinear.scalar c := by
    intro i
    let G := GeneralLinear (B.size i) F.Carrier
    let : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
    let : BorelSpace (G ⧸ Subgroup.center G) := ⟨rfl⟩
    obtain ⟨μ, hμ⟩ := (glBlockCentralQuotientTopology F T (B.size i)).1.2.2.2.2.1
    obtain ⟨had, c, _⟩ := h i μ
    exact ⟨had, c.character.comp GeneralLinear.scalarToCenter,
      fun a => c.norm_eq_one (GeneralLinear.scalarToCenter a),
      fun a => c.acts (GeneralLinear.scalarToCenter a)⟩
  have hadm := fun i => (hfac i).1
  choose c hc hact using fun i => (hfac i).2
  have hbound : ∀ i, WeakJacquetBounds T (σ i) := fun i =>
    (criterion F T _ (B.positive i) _ (σ i) (c i) (hadm i) (hc i) (hact i)).mp (h i)
  have had : IsAdmissible (T.normalizedProductInduced B σ) :=
    AllFieldBZ.Parabolic.normalizedInductionAdmissibility F T B _ (B.blockTensor σ)
      (FiniteTensor.isAdmissible_external σ hadm)
  have hunit : ∀ a, ‖((∏ i, c i) a : ℂ)‖ = 1 := by
    intro a
    rw [MonoidHom.finsetProd_apply, Units.coe_prod, norm_prod]
    exact Finset.prod_eq_one fun i _ => hc i a
  exact (criterion F T n hn _ (T.normalizedProductInduced B σ) _ had hunit
    (T.hasScalarCharacter_normalizedProductInduced B hact)).mpr
    (T.weakJacquetBounds_normalizedProduct B σ hn hadm hbound)

end Langlands.AllFieldBZ.Classification
