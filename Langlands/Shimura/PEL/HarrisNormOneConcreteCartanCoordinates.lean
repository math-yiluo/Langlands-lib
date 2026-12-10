import Langlands.Analysis.VandermondeLeadingTerm
import Langlands.Shimura.PEL.HarrisNormOneReindexedCartanCoordinates
import Langlands.Shimura.PEL.HarrisNormOneTranslatedCharacterDecay
import Langlands.Shimura.Unitary.HarrisSplitCartanNormalForm

/-! # Diagonal coordinates on the Harris elliptic and split Cartans -/

noncomputable section

open Algebra Matrix NumberField
open Langlands.Analysis
open Langlands.Algebra.RankOneMatrix (splitElement weight wittConjugation)
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)

local notation "n" => (r + 2)
local notation "I" => E →+* ℝ
local notation "dist" => C.distinguished
local notation "dist'" => re C.distinguished
local notation "last" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → Mat)
local notation "M'" => (J → Mat)
local notation "G₁" => normOne D.rationalInvolution
local notation "𝔧" => normOneMatrixLie D C
local notation "ι" => harrisNormOneReindexedUnitaryInclusion D C re
local notation "j" => harrisNormOneReindexedLieInclusion D C re
local notation "ρ" => normOneMatrixRealization D C
local notation "δ" => normOneConjugatedMatrixRealization D C
local notation "exp₁" => harrisNormOneMatrixExponential D C
local notation "P" => harrisSplitCartanPhases (r := r) dist'
local notation "k" => rankOneVandermondeWeights r dist
local notation "boost" => fun t => (harrisNormOneBoost D C re t).val

open private matrixConjugation from Langlands.Shimura.PEL.HarrisNormOneCartanRadialSlice
open private boost_eq_witt witt_shared_phase_diagonal from
  Langlands.Shimura.Unitary.HarrisSplitCartanNormalForm

/-- The imaginary diagonal generators in the norm-one Lie model. -/
def harrisNormOneEllipticGenerator {m : ℕ} (e₀ : Fin m ≃ J × Fin n) :
    (Fin m → ℝ) →ₗ[ℝ] 𝔧 :=
  (j).comp ((harrisEllipticCartanLie n J dist').comp (harrisCartanParameterReindex e₀).toLinearMap)

theorem harrisNormOneEllipticGenerator_commute {m : ℕ} (e₀ : Fin m ≃ J × Fin n)
    (x y : Fin m → ℝ) :
    Commute (harrisNormOneEllipticGenerator D C re e₀ x : M)
      (harrisNormOneEllipticGenerator D C re e₀ y : M) :=
  (harrisEllipticCartanLie_commute (d := dist') (harrisCartanParameterReindex e₀ x)
    (harrisCartanParameterReindex e₀ y)).map (harrisMatrixReindex re n).symm

theorem harrisNormOneEllipticExponential_eq_chart {m : ℕ} (e₀ : Fin m ≃ J × Fin n)
    (x : Fin m → ℝ) :
    exp₁ (harrisNormOneEllipticGenerator D C re e₀ x) =
      ι (harrisEllipticCartan n J dist' (harrisCartanParameterReindex e₀ x)) :=
  harrisNormOneReindexedExponential D C re _

theorem harrisNormOneEllipticExponential_diagonal {m : ℕ} (e₀ : Fin m ≃ J × Fin n)
    (x : Fin m → ℝ) :
    δ 1 (exp₁ (harrisNormOneEllipticGenerator D C re e₀ x)) =
      fun v => diagonal (fun i => Complex.exp ((x (e₀.symm (re v, i)) : ℂ) * Complex.I)) := by
  rw [normOneConjugatedMatrixRealization_apply, harrisNormOneEllipticExponential_eq_chart,
    normOneMatrixRealization_reindexedUnitaryInclusion]
  simp only [Units.val_one, one_mul, inv_one, mul_one]
  funext v
  exact harrisEllipticCartan_matrix _ (re v)

/-- The change from signature coordinates to Witt coordinates at the split place. -/
def harrisNormOneWittCoordinates (r₀ : ℕ) {V : Type*} [DecidableEq V] (v₀ : V) :
    (V → Matrix (Fin (r₀ + 2)) (Fin (r₀ + 2)) ℂ)ˣ :=
  MulEquiv.piUnits.symm fun v => if v = v₀ then (harrisWittMatrixUnit r₀)⁻¹ else 1

local notation "s" => harrisNormOneWittCoordinates r dist
local notation "κ" => matrixConjugation s

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem witt_coordinates_at (B : M) (v : I) :
    (κ B) v = if v = dist then
      (wittConjugation (harrisWitt_indices_ne r)).symm (B v) else B v := by
  change ((s : M) * B * ↑s⁻¹) v = _
  change (↑(if v = dist then (harrisWittMatrixUnit r)⁻¹ else 1) : Mat) * B v *
    (↑((if v = dist then (harrisWittMatrixUnit r)⁻¹ else 1)⁻¹) : Mat) = _
  by_cases hv : v = dist
  · simp only [ite_eq_left hv, inv_inv]
    rw [AlgEquiv.eq_symm_apply, harrisWittConjugation_eq]
    calc
      _ = ((harrisWittMatrixUnit r : Mat) * ↑(harrisWittMatrixUnit r)⁻¹) * B v *
          ((harrisWittMatrixUnit r : Mat) * ↑(harrisWittMatrixUnit r)⁻¹) := by noncomm_ring
      _ = _ := by simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one]
  · simp [hv]

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem conjugate_shared_diagonal (z : I → Fin n → ℂ) (hz : z dist 0 = z dist last) :
    κ (fun v => diagonal (z v)) = fun v => diagonal (z v) := by
  funext v
  rw [witt_coordinates_at]
  by_cases hv : v = dist
  · subst v
    rw [ite_eq_left rfl, AlgEquiv.symm_apply_eq]
    exact (witt_shared_phase_diagonal (z dist) hz).symm
  · rw [ite_eq_right hv]

theorem harrisNormOneBoost_diagonal (t : ℝ) :
    δ s (boost t) = fun v => diagonal (fun i => (Real.exp (k v i * t) : ℂ)) := by
  change κ (ρ (ι (harrisBallBoost J dist' r t))) = _
  rw [normOneMatrixRealization_reindexedUnitaryInclusion]
  funext v
  rw [witt_coordinates_at]
  change (if v = dist then (wittConjugation (harrisWitt_indices_ne r)).symm
    (harrisUnitaryMatrix (harrisBallBoost J dist' r t) (re v))
      else harrisUnitaryMatrix (harrisBallBoost J dist' r t) (re v)) = _
  by_cases hv : v = dist
  · subst v
    rw [ite_eq_left rfl, boost_eq_witt, AlgEquiv.symm_apply_apply]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun p => ?_) i
    · simp [rankOneVandermondeWeights, (harrisWitt_indices_ne r).symm]
    · rw [Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun q => ?_) p
      · simp [rankOneVandermondeWeights]
      · simp [rankOneVandermondeWeights, Fin.castSucc_ne_last]
  · rw [ite_eq_right hv, harrisBallBoost_matrix_of_ne t (re v) (fun h => hv (re.injective h))]
    simp [rankOneVandermondeWeights, hv, diagonal_one]

/-- The real split direction is indexed by the inverse image of the distinguished
first matrix coordinate. It occupies coordinate zero when `e₀` sends zero there. -/
def harrisNormOneSplitGenerator {m : ℕ} (e₀ : Fin (m + 1) ≃ J × Fin n) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] 𝔧 :=
  (j).comp ((harrisSplitCartanLie r J dist').comp (harrisCartanParameterReindex e₀).toLinearMap)

variable {m : ℕ} (e₀ : Fin (m + 1) ≃ J × Fin (r + 2))

local notation "X" => harrisNormOneSplitGenerator D C re e₀
local notation "p" => harrisCartanParameterReindex e₀

theorem harrisNormOneSplitGenerator_injective : Function.Injective X :=
  (harrisNormOneReindexedLieInclusion_injective D C re).comp
    ((harrisSplitCartanLie_injective (d := dist')).comp (p).injective)

theorem harrisNormOneSplitGenerator_commute (x y : Fin (m + 1) → ℝ) :
    Commute (X x : M) (X y : M) :=
  (harrisSplitCartanLie_commute (d := dist') (p x) (p y)).map (harrisMatrixReindex re n).symm

theorem harrisNormOneSplitExponential_eq_chart (x : Fin (m + 1) → ℝ) :
    exp₁ (X x) = ι (harrisSplitCartan r J dist' (p x)) :=
  harrisNormOneReindexedExponential D C re _

private theorem conjugate_split_lie (x : Fin (m + 1) → ℝ) :
    κ (X x : M) = fun v => diagonal (fun i =>
      (P (p x) (re v) i : ℂ) * Complex.I + (p x dist' 0 : ℂ) * (k v i : ℂ)) := by
  have hphase : P (p x) dist' 0 = P (p x) dist' last := by
    simp [harrisSplitCartanPhases_apply, (harrisWitt_indices_ne r).symm]
  let z (v : I) (i : Fin n) := (P (p x) (re v) i : ℂ) * Complex.I
  let Y : M := (harrisMatrixReindex re n).symm (harrisBallSplitGenerator J dist' r : M')
  have hX : (X x : M) = (fun v => diagonal (z v)) + p x dist' 0 • Y := by
    change (harrisMatrixReindex re n).symm
      ((harrisSplitCartanLie r J dist' (p x)) : M') = _
    funext v
    change ((harrisSplitCartanLie r J dist' (p x)) : M') (re v) = _
    rw [harrisSplitCartanLie]
    rfl
  have hY : κ Y = fun v => diagonal (fun i => (k v i : ℂ)) := by
    funext v
    rw [witt_coordinates_at]
    have hv (a : I) : Y a = (Pi.single dist'
        (wittConjugation (harrisWitt_indices_ne r) (splitElement 0 last)) : M') (re a) := by
      change (harrisBallSplitGenerator J dist' r : M') (re a) = _
      rw [harrisBallSplitGenerator_eq_wittLie, harrisWittLie_matrices]
    rw [hv]
    by_cases h : v = dist
    · subst v
      rw [ite_eq_left rfl, Pi.single_eq_same]
      change (wittConjugation (harrisWitt_indices_ne r)).symm
        (wittConjugation (harrisWitt_indices_ne r) (splitElement 0 last)) = _
      rw [AlgEquiv.symm_apply_apply]
      simp [splitElement, rankOneVandermondeWeights, weight]
    · rw [ite_eq_right h, Pi.single_eq_of_ne (fun he => h (re.injective he))]
      simp [rankOneVandermondeWeights, h]
  rw [hX, map_add, conjugate_shared_diagonal D C z (congrArg (fun a : ℝ => (a : ℂ) * Complex.I) hphase)]
  rw [← IsScalarTower.algebraMap_smul ℂ (p x dist' 0) Y, map_smul, hY]
  funext v
  change diagonal (z v) + (p x dist' 0 : ℂ) • diagonal (fun i => (k v i : ℂ)) = _
  rw [← diagonal_smul, ← diagonal_add]
  rfl

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem commute_of_conjugate_diagonal {a b : M} {z z' : I → Fin n → ℂ}
    (ha : κ a = fun v => diagonal (z v)) (hb : κ b = fun v => diagonal (z' v)) :
    Commute a b := by
  apply Commute.of_map (f := κ) (κ).injective
  rw [ha, hb]
  funext v
  change diagonal (z v) * diagonal (z' v) = diagonal (z' v) * diagonal (z v)
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => mul_comm (z v i) (z' v i))

/-- Any fixed translate diagonal in the same Witt coordinates commutes with the split Lie generators. -/
theorem harrisNormOneSplitGenerator_commute_translate (b : G₁) (z : I → Fin n → ℂ)
    (hb : δ s b = fun v => diagonal (z v)) (x : Fin (m + 1) → ℝ) :
    Commute (ρ b) (X x : M) :=
  commute_of_conjugate_diagonal D C hb (conjugate_split_lie D C re e₀ x)

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Fintype J] [DecidableEq J] in
private theorem split_coordinate (he : e₀ 0 = (dist', 0)) (x : Fin (m + 1) → ℝ) :
    p x dist' 0 = x 0 := by
  rw [harrisCartanParameterReindex_apply, ← he, e₀.symm_apply_apply]

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Fintype J] in
private theorem shared_phases_eq (he : e₀ 0 = (dist', 0)) {x y : Fin (m + 1) → ℝ}
    (hxy : Fin.tail x = Fin.tail y) : P (p x) = P (p y) := by
  have eq_at (a : J × Fin n) (ha : a ≠ (dist', 0)) : x (e₀.symm a) = y (e₀.symm a) := by
    have hne : e₀.symm a ≠ 0 := fun h => ha (by rw [← he, ← h, e₀.apply_symm_apply])
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hne
    rw [← hi]
    exact congrFun hxy i
  funext v i
  simp only [harrisSplitCartanPhases_apply, harrisCartanParameterReindex_apply]
  by_cases h : v = dist' ∧ i = 0
  · rw [ite_eq_left h, ite_eq_left h]
    exact eq_at (v, last) (fun h' => (harrisWitt_indices_ne r).symm (congrArg Prod.snd h'))
  · rw [ite_eq_right h, ite_eq_right h]
    exact eq_at (v, i) (fun h' => h (Prod.mk.inj h'))

/-- The phase diagonal is the shared-angle array at split coordinate zero. -/
def harrisNormOneSplitAngles : (Fin m → ℝ) →ₗ[ℝ] (I → Fin n → ℝ) where
  toFun x v i := P (p (Fin.cons 0 x)) (re v) i
  map_add' x y := by
    have hc : Fin.cons 0 (x + y) =
        (Fin.cons 0 x : Fin (m + 1) → ℝ) + (Fin.cons 0 y : Fin (m + 1) → ℝ) := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    funext v i
    simp [hc]
  map_smul' t x := by
    have hc : Fin.cons 0 (t • x) = t • (Fin.cons 0 x : Fin (m + 1) → ℝ) := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    funext v i
    simp [hc]

private theorem split_exponential_at_zero (he : e₀ 0 = (dist', 0)) (x : Fin m → ℝ) :
    δ s (exp₁ (X (Fin.cons 0 x))) = fun v => diagonal (fun i =>
      Complex.exp ((harrisNormOneSplitAngles D C re e₀ x v i : ℂ) * Complex.I)) := by
  rw [harrisNormOneSplitExponential_eq_chart, harrisSplitCartan_eq_boost_mul_elliptic,
    split_coordinate D C re e₀ he, Fin.cons_zero, harrisBallBoost_zero, one_mul]
  change κ (ρ (ι _)) = _
  rw [normOneMatrixRealization_reindexedUnitaryInclusion]
  have hθ : (harrisMatrixReindex re n).symm
      (harrisUnitaryMatrix (harrisEllipticCartan n J dist' (P (p (Fin.cons 0 x))))) =
      fun v => diagonal (fun i => Complex.exp ((harrisNormOneSplitAngles D C re e₀ x v i : ℂ) * Complex.I)) :=
    funext fun v => harrisEllipticCartan_matrix _ (re v)
  rw [hθ, conjugate_shared_diagonal]
  change Complex.exp ((P (p (Fin.cons 0 x)) dist' 0 : ℂ) * Complex.I) =
    Complex.exp ((P (p (Fin.cons 0 x)) dist' last : ℂ) * Complex.I)
  simp [harrisSplitCartanPhases_apply, (harrisWitt_indices_ne r).symm]

/-- The split coordinate is translated by the boost, and the zero slice of a
fixed diagonal translate is obtained by multiplying the shared phase diagonal. -/
def HarrisNormOneConcreteSplitCartanStatement : Prop :=
  e₀ 0 = (dist', 0) →
  ∀ (b : G₁) (z : I → Fin n → ℂ), (δ s b = fun v => diagonal (z v)) →
    let τ (x : Fin (m + 1) → ℝ) := b * exp₁ (X x)
    (∀ t x, boost t * τ x = τ (Fin.cons (t + x 0) (Fin.tail x))) ∧
    (∀ x, δ s (τ (Fin.cons 0 x)) = fun v => diagonal (fun i =>
      z v i * Complex.exp ((harrisNormOneSplitAngles D C re e₀ x v i : ℂ) * Complex.I)))

theorem harrisNormOneConcreteSplitCartan : HarrisNormOneConcreteSplitCartanStatement D C re e₀ := by
  intro he b z hb τ
  constructor
  · intro t x
    have hcomm : Commute (boost t) b := by
      apply Commute.of_map (f := ρ)
      · intro a a' h
        exact (isClosedEmbedding_normOneMatrixUnit D C).injective (Units.ext h)
      · apply commute_of_conjugate_diagonal D C (z' := z)
        · exact harrisNormOneBoost_diagonal D C re t
        · exact hb
    change boost t * (b * exp₁ (X x)) = b * exp₁ (X (Fin.cons (t + x 0) (Fin.tail x)))
    rw [← mul_assoc, hcomm.eq, mul_assoc]
    congr 1
    simp only [harrisNormOneSplitExponential_eq_chart, harrisSplitCartan_eq_boost_mul_elliptic,
      split_coordinate D C re e₀ he, Fin.cons_zero]
    change ι (harrisBallBoost J dist' r t) * (ι _) = _
    rw [← map_mul, ← mul_assoc, ← harrisBallBoost_add]
    rw [shared_phases_eq D C re e₀ he (x := x)
      (y := Fin.cons (t + x 0) (Fin.tail x)) (by simp)]
  · intro x
    change δ s (b * exp₁ (X (Fin.cons 0 x))) = _
    rw [map_mul, hb, split_exponential_at_zero D C re e₀ he]
    funext v
    exact diagonal_mul_diagonal _ _

theorem harrisNormOneSplitPoint_diagonal (he : e₀ 0 = (dist', 0)) (b : G₁) (z : I → Fin n → ℂ)
    (hb : δ s b = fun v => diagonal (z v)) (t : ℝ) (x : Fin m → ℝ) :
    δ s (b * exp₁ (X (Fin.cons t x))) = fun v => diagonal (fun i =>
      (Real.exp (k v i * t) : ℂ) *
        (z v i * Complex.exp ((harrisNormOneSplitAngles D C re e₀ x v i : ℂ) * Complex.I))) := by
  obtain ⟨hshift, hzero⟩ := harrisNormOneConcreteSplitCartan D C re e₀ he b z hb
  have ht := hshift t (Fin.cons 0 x)
  simp only [Fin.cons_zero, Fin.tail_cons, add_zero] at ht
  rw [← ht, map_mul, harrisNormOneBoost_diagonal, hzero]
  funext v
  exact diagonal_mul_diagonal _ _

end Langlands.Shimura.KottwitzReal
