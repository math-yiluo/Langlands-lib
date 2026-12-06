import Langlands.Shimura.PEL.HarrisKottwitzDualIntegralWeight
import Langlands.Shimura.PEL.HarrisKottwitzMatrixCenter
import Langlands.Shimura.PEL.HarrisKottwitzNormOneMatrixTests
import Langlands.Shimura.PEL.HarrisKottwitzProductCoverExtension

/-! # The inverse coefficient character on the Harris scalar circles -/

noncomputable section

open NumberField _root_.Algebra Langlands.Archimedean.Kostant
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The inverse of a central character, restricted to the scalar-circle product in the
norm-one matrix chart. -/
def harrisNormOneInverseScalarCharacter (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (hn : 0 < n)
    (χ : Subgroup.center G →* ℂˣ) : (I → Circle) →* ℂ :=
  (Units.coeHom ℂ).comp ((invMonoidHom : ℂˣ →* ℂˣ).comp
    ((harrisNormOneMatrixCentralCharacter D C hr χ).comp
      (harrisSignatureCenterEquiv d hn).toMonoidHom))

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem harrisSignatureCircleScalar_matrix (z : I → Circle) (j : I) :
    (harrisSignatureCircleScalar n d z).val.val j = (z j : ℂ) • (1 : Mat) := by
  have h := congrArg (fun u : signatureUnitary n (harrisPositiveRank n d j) => u.val.val)
    (harrisSignatureCircleScalar_component n d z j)
  change (harrisSignatureCircleScalar n d z).val.val j = algebraMap ℂ Mat (z j : ℂ) at h
  rw [h, Algebra.algebraMap_eq_smul_one]

/-- The scalar exponents in the inverse coefficient character are the sums of the
contragredient highest weights at the individual places. -/
theorem harrisNormOneInverseScalarCharacter_eq_harrisScalarPowerCharacter
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (hn : 0 < n)
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (f : Module.Dual ℂ (ℂ ⊗[L] W)) (wt : I → Fin n → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wt i p : ℂ)) f) :
    harrisNormOneInverseScalarCharacter D C hr hn χ =
      harrisScalarPowerCharacter (fun i => ∑ p, wt i p) := by
  apply MonoidHom.functions_ext ℂ
  intro i u
  let t : I → Circle := Pi.mulSingle i u
  let g : Subgroup.center U := harrisSignatureCenterEquiv d hn t
  let p := (harrisNormOneMatrixChart D C hr).symm g.val
  let z : Subgroup.center G := ⟨p.val, (mem_center_normOne_iff σ p).mp
    ((Subgroup.centerCongr (harrisNormOneMatrixChart D C hr).symm.toMulEquiv g).property)⟩
  have hν : multiplier σ z.val = 1 :=
    MonoidHom.mem_ker.mp (D.normOne_eq_multiplierKer C hr ▸ p.property)
  have hpt (j : I) :
      pointMatrices D C z.val j = if j = i then (u : ℂ) • 1 else 1 := by
    have h := congrArg (fun q : HarrisRealGroup n I d => q.val.1.val j)
      (harrisNormOneGroupChart_inclusion D C hr p)
    change (harrisNormOneMatrixChart D C hr p).val.val j = pointMatrices D C z.val j at h
    rw [show harrisNormOneMatrixChart D C hr p = g.val from
      (harrisNormOneMatrixChart D C hr).apply_symm_apply g.val] at h
    rw [← h, harrisSignatureCenterEquiv_val, harrisSignatureCircleScalar_matrix]
    by_cases hj : j = i <;> simp [t, hj, Pi.mulSingle_eq_of_ne]
  have hz := inv_centralCharacter_eq_zpow_sum_harrisCoefficientDualHighestWeight
    D C ρ χ hχ f wt hf z hν i u hpt
  change ((χ z)⁻¹ : ℂˣ).val = harrisScalarPowerCharacter (fun j => ∑ p, wt j p) t
  rw [hz, harrisScalarPowerCharacter_apply, Finset.prod_eq_single i]
  · rw [show t i = u by simp [t]]
    exact map_zpow (Units.coeHom ℂ) (Circle.toUnits u) (∑ p, wt i p)
  · intro j _ hj
    simp [t, Pi.mulSingle_eq_of_ne hj]
  · simp

/-- The inverse central-character test on actual norm-one points is equivalent to the
scalar power character on the matrix circles. -/
theorem harrisNormOneRestrictedCentralCharacter_iff_harrisScalarPower
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (hn : 0 < n)
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (f : Module.Dual ℂ (ℂ ⊗[L] W)) (wt : I → Fin n → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wt i p : ℂ)) f)
    (π : ↥(normOne σ) →* (V →L[ℂ] V)) :
    (∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : V),
      π ⟨z.val, hz⟩ x = (((χ z)⁻¹ : ℂˣ) : ℂ) • x) ↔
      ∀ (t : I → Circle) (x : V),
        π ((harrisNormOneMatrixChart D C hr).symm (harrisSignatureCircleScalar n d t)) x =
          harrisScalarPowerCharacter (fun i => ∑ p, wt i p) t • x := by
  let χi := (invMonoidHom : ℂˣ →* ℂˣ).comp χ
  let e := harrisSignatureCenterEquiv d hn
  change (∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : V),
    π ⟨z.val, hz⟩ x = (χi z : ℂ) • x) ↔ _
  rw [harrisNormOneMatrixCentralCharacter_iff]
  have hχi := harrisNormOneInverseScalarCharacter_eq_harrisScalarPowerCharacter
    D C ρ hr hn χ hχ f wt hf
  constructor
  · intro h t x
    have ht := h (e t) x
    change π ((harrisNormOneMatrixChart D C hr).symm (harrisSignatureCircleScalar n d t)) x =
      harrisNormOneInverseScalarCharacter D C hr hn χ t • x at ht
    simpa only [hχi] using ht
  · intro h z x
    obtain ⟨t, rfl⟩ := e.surjective z
    change π ((harrisNormOneMatrixChart D C hr).symm (harrisSignatureCircleScalar n d t)) x =
      harrisNormOneInverseScalarCharacter D C hr hn χ t • x
    rw [hχi]
    exact h t x

end Langlands.Shimura.KottwitzReal
