import Langlands.Representation.Whittaker.MirabolicCompactTwistedPairingProof

/-! # The scalar integral pairing on the compact mirabolic model -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration Topology Whittaker

universe uF

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
  (ψ : UnitaryAdditiveCharacter F) (n : ℕ)

local notation "Ψ" => ψ.scale (-1)
local notation "P" => mirabolic n F
local notation "N" => Mirabolic.upperUnipotent n F
local notation "Q" => LeftQuotient (Mirabolic.upperUnipotent n F)

/-- Multiply two compact Kirillov functions of opposite characters and
descend to the unipotent quotient of the mirabolic subgroup. -/
def mirabolicQuotientProduct
    (f : MirabolicCompactFunctions ψ n) (g : MirabolicCompactFunctions Ψ n) : Q → ℂ :=
  descend N (fun x => mirabolicCompactEval ψ n f x * mirabolicCompactEval Ψ n g x) (by
    intro u x
    change mirabolicEval ψ n f.val (u.val * x) * mirabolicEval Ψ n g.val (u.val * x) = _
    rw [mirabolicEval_covariance, mirabolicEval_covariance, mul_mul_mul_comm,
      mul_comm (↑(mirabolicCharacter ψ n u) : ℂ),
      MirabolicCompactTwistedPairing.mirabolicCharacter_scale_neg_one_mul, one_mul]
    rfl)

@[simp]
theorem mirabolicQuotientProduct_mk (f : MirabolicCompactFunctions ψ n)
    (g : MirabolicCompactFunctions Ψ n) (x : P) :
    mirabolicQuotientProduct ψ n f g (Quotient.mk _ x) =
      mirabolicCompactEval ψ n f x * mirabolicCompactEval Ψ n g x := rfl

theorem continuous_mirabolicQuotientProduct (f : MirabolicCompactFunctions ψ n)
    (g : MirabolicCompactFunctions Ψ n) : Continuous (mirabolicQuotientProduct ψ n f g) := by
  have : IsTopologicalGroup P := inferInstance
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact (Induction.eval_isLocallyConstant _ _ f.val).continuous.mul
    (Induction.eval_isLocallyConstant _ _ g.val).continuous

variable [T2Space F]

theorem hasCompactSupport_mirabolicQuotientProduct (f : MirabolicCompactFunctions ψ n)
    (g : MirabolicCompactFunctions Ψ n) :
    HasCompactSupport (mirabolicQuotientProduct ψ n f g) := by
  have : T2Space Q := leftQuotient_t2Space N Mirabolic.upperUnipotent_isClosed
  refine HasCompactSupport.intro f.property fun q hq => ?_
  induction q using Quotient.inductionOn with
  | h x =>
    rw [mirabolicQuotientProduct_mk]
    have hf : mirabolicCompactEval ψ n f x = 0 := by
      by_contra hn
      exact hq ⟨x, hn, rfl⟩
    rw [hf, zero_mul]

variable [MeasurableSpace (LeftQuotient (Mirabolic.upperUnipotent n F))]
  [BorelSpace (LeftQuotient (Mirabolic.upperUnipotent n F))]
  (ν : Measure (LeftQuotient (Mirabolic.upperUnipotent n F))) [IsFiniteMeasureOnCompacts ν]

theorem integrable_mirabolicQuotientProduct (f : MirabolicCompactFunctions ψ n)
    (g : MirabolicCompactFunctions Ψ n) : Integrable (mirabolicQuotientProduct ψ n f g) ν :=
  (continuous_mirabolicQuotientProduct ψ n f g).integrable_of_hasCompactSupport
    (hasCompactSupport_mirabolicQuotientProduct ψ n f g)

set_option maxHeartbeats 1300000 in
/-- The literal quotient integral gives an invariant pairing on the two
compact inductions for every supplied right-invariant measure. -/
def mirabolicQuotientBilinearForm
    (hinv : ∀ a : P, MeasurePreserving (rightTranslate N a) ν ν) :
    InvariantBilinear.forms (mirabolicCompactInduced ψ n) (mirabolicCompactInduced Ψ n)
      (fun _ => (1 : ℂ)) := by
  let Z := mirabolicQuotientProduct ψ n
  let I := integrable_mirabolicQuotientProduct ψ n ν
  have eadd₁ (f f' : MirabolicCompactFunctions ψ n) (g : MirabolicCompactFunctions Ψ n) :
      Z (f + f') g = fun x => Z f g x + Z f' g x := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change (mirabolicCompactEval ψ n f x + mirabolicCompactEval ψ n f' x) *
        mirabolicCompactEval Ψ n g x = _
      simp only [Z, mirabolicQuotientProduct_mk, add_mul]
  have eadd₂ (f : MirabolicCompactFunctions ψ n) (g g' : MirabolicCompactFunctions Ψ n) :
      Z f (g + g') = fun x => Z f g x + Z f g' x := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change mirabolicCompactEval ψ n f x *
        (mirabolicCompactEval Ψ n g x + mirabolicCompactEval Ψ n g' x) = _
      simp only [Z, mirabolicQuotientProduct_mk, mul_add]
  have esmul₁ (a : ℂ) (f : MirabolicCompactFunctions ψ n) (g : MirabolicCompactFunctions Ψ n) :
      Z (a • f) g = fun x => a • Z f g x := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change (a * mirabolicCompactEval ψ n f x) * mirabolicCompactEval Ψ n g x = _
      simp only [Z, mirabolicQuotientProduct_mk, smul_eq_mul, mul_assoc]
  have esmul₂ (a : ℂ) (f : MirabolicCompactFunctions ψ n) (g : MirabolicCompactFunctions Ψ n) :
      Z f (a • g) = fun x => a • Z f g x := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change mirabolicCompactEval ψ n f x * (a * mirabolicCompactEval Ψ n g x) = _
      simp only [Z, mirabolicQuotientProduct_mk, smul_eq_mul, mul_left_comm]
  let B : MirabolicCompactFunctions ψ n →ₗ[ℂ] MirabolicCompactFunctions Ψ n →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun f g => ∫ q, Z f g q ∂ν)
      (fun f f' g => by rw [eadd₁, integral_add (I f g) (I f' g)])
      (fun a f g => by rw [esmul₁, integral_smul])
      (fun f g g' => by rw [eadd₂, integral_add (I f g) (I f g')])
      (fun a f g => by rw [esmul₂, integral_smul])
  refine ⟨B, fun a f g => ?_⟩
  have he : Z (mirabolicCompactInduced ψ n a f) (mirabolicCompactInduced Ψ n a g) =
      Z f g ∘ rightTranslate N a := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  change (∫ q, Z (mirabolicCompactInduced ψ n a f) (mirabolicCompactInduced Ψ n a g) q ∂ν) =
    1 * ∫ q, Z f g q ∂ν
  rw [he, one_mul]
  exact (hinv a).integral_comp (rightTranslate N a).toMeasurableEquiv.measurableEmbedding (Z f g)

@[simp]
theorem mirabolicQuotientBilinearForm_apply
    (_hinv : ∀ a : P, MeasurePreserving (rightTranslate N a) ν ν)
    (f : MirabolicCompactFunctions ψ n) (g : MirabolicCompactFunctions Ψ n) :
    (mirabolicQuotientBilinearForm ψ n ν _hinv).val f g =
      ∫ q, mirabolicQuotientProduct ψ n f g q ∂ν := rfl

end Langlands.Shahidi
