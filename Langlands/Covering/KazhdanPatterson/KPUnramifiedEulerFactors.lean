import Langlands.Covering.KazhdanPatterson.KPUnramifiedTwist
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFactors
import Langlands.Representation.Plancherel.RationalUnramifiedDensity

/-! # The root Euler factors on the unramified parameter torus -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutationInversions)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap)
open Conductor.UnramifiedPrincipalSeries (character ord)
open Plancherel (finiteLaurentEvaluation)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem torusCoordinates_powerSection (t : Fin r → Fˣ) :
    kpTorusCoordinates σ (kpTorusPowerSection σ H c n hA hσ t).val = t ^ n := by
  have h := diagonalUnits_kpTorusCoordinates σ (kpTorusPowerSection σ H c n hA hσ t).val
  rw [kpTorusPowerSection_apply_coe, projection_sectionMap] at h
  funext i
  apply Units.ext
  have hi := congrArg (fun g : GeneralLinear r F => g i i) h
  simpa only [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_eq] using hi

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagonalCharacter_mulSingle (z : Fin r → ℂˣ) (i : Fin r) (x : Fˣ) :
    kpUnramifiedDiagonalCharacter hϖ z (Pi.mulSingle i x) = character hϖ (z i) x := by
  rw [kpUnramifiedDiagonalCharacter_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.mulSingle_eq_of_ne hj]
  · simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem character_rootDiagonal (z : Fin r → ℂˣ) (i j : Fin r) (x : Fˣ) :
    kpUnramifiedDiagonalCharacter hϖ z (kpRootDiagonal i j x ^ n) =
      character hϖ (z i ^ n / z j ^ n) x := by
  change kpUnramifiedDiagonalCharacter hϖ z ((Pi.mulSingle i x * (Pi.mulSingle j x)⁻¹) ^ n) = _
  rw [map_pow, map_mul, map_inv, diagonalCharacter_mulSingle, diagonalCharacter_mulSingle]
  simp only [Conductor.UnramifiedPrincipalSeries.character_apply, div_eq_mul_inv,
    mul_zpow, inv_zpow, mul_pow, inv_pow]
  rw [← zpow_natCast (z i ^ ord hϖ x), ← zpow_natCast (z j ^ ord hϖ x),
    zpow_comm (z i) (ord hϖ x) (n : ℤ), zpow_comm (z j) (ord hϖ x) (n : ℤ), zpow_natCast, zpow_natCast]

/-- The actual twisted root character multiplies the original one by the unramified
    character whose uniformizer value is `z i ^ n / z j ^ n`. -/
theorem kpRootPowerCharacter_unramifiedTwist (P : KPPrincipalSeriesCharacter σ D ε)
    (z : Fin r → ℂˣ) (i j : Fin r) :
    kpRootPowerCharacter σ H c n hA hσ
        (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).centralCharacter i j =
      kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j * character hϖ (z i ^ n / z j ^ n) := by
  apply MonoidHom.ext
  intro x
  let t := kpRootDiagonal i j x
  let y := kpTorusPowerSection σ H c n hA hσ t
  change P.centralCharacter y * kpUnramifiedDiagonalCharacter hϖ z (kpTorusCoordinates σ y.val) = _
  rw [show kpTorusCoordinates σ y.val = t ^ n from torusCoordinates_powerSection σ H c hA hσ t,
    character_rootDiagonal]
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem unramified_mul_character_iff (χ : Fˣ →* ℂˣ) (a : ℂˣ) :
    (∀ x ∈ FML.unitGroup F, (χ * character hϖ a) x = 1) ↔
      (∀ x ∈ FML.unitGroup F, χ x = 1) := by
  have h (x : Fˣ) (hx : x ∈ FML.unitGroup F) : (χ * character hϖ a) x = χ x := by
    change χ x * character hϖ a x = χ x
    rw [Conductor.UnramifiedPrincipalSeries.character_unit hϖ a ((Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F) x).mp hx), mul_one]
  exact ⟨fun hχ x hx => (h x hx).symm.trans (hχ x hx), fun hχ x hx => (h x hx).trans (hχ x hx)⟩

/-- The reciprocal Euler factor of an unramified twist of a root character is
    the evaluation of this Laurent polynomial. -/
def kpRootEulerFactorPolynomial (n : ℕ) {r : ℕ} (ϖ : Fˣ) (χ : Fˣ →* ℂˣ) (i j : Fin r) :
    AddMonoidAlgebra ℂ (Fin r → ℤ) := by
  classical
  exact if ∀ x ∈ FML.unitGroup F, χ x = 1 then
    1 - AddMonoidAlgebra.single (Pi.single i (n : ℤ) - Pi.single j (n : ℤ)) (χ ϖ : ℂ)
  else 1

private theorem prod_root_monomial (n : ℕ) (z : Fin r → ℂˣ) (i j : Fin r) :
    (∏ k : Fin r, ((z k ^ ((Pi.single i (n : ℤ) - Pi.single j (n : ℤ) : Fin r → ℤ) k) : ℂˣ) : ℂ)) =
      ((z i ^ n / z j ^ n : ℂˣ) : ℂ) := by
  classical
  simp only [Pi.sub_apply, zpow_sub, ← div_eq_mul_inv, Units.val_div_eq_div_val,
    Finset.prod_div_distrib]
  have h (i : Fin r) : (∏ k : Fin r, ((z k ^ (Pi.single i (n : ℤ) : Fin r → ℤ) k : ℂˣ) : ℂ)) =
      ((z i ^ n : ℂˣ) : ℂ) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · simp
  rw [h, h]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Evaluation gives the actual reciprocal Euler factor with its unramified or
    ramified value. -/
theorem kpRootEulerFactorPolynomial_eval (χ : Fˣ →* ℂˣ) (z : Fin r → ℂˣ) (i j : Fin r) :
    finiteLaurentEvaluation z (kpRootEulerFactorPolynomial n ϖ χ i j) =
      kpInverseTateFactor ϖ (χ * character hϖ (z i ^ n / z j ^ n)) := by
  classical
  unfold kpRootEulerFactorPolynomial kpInverseTateFactor
  rw [unramified_mul_character_iff hϖ]
  split
  · simp only [map_sub, map_one, Plancherel.finiteLaurentEvaluation_single, prod_root_monomial,
      MonoidHom.mul_apply, Conductor.UnramifiedPrincipalSeries.character_uniformizer, Units.val_mul]
  · exact map_one _

/-- The Laurent product giving the regularizing factor of a Weyl integral on
    the unramified parameter torus. -/
def kpRegularizingPolynomial (n : ℕ) {r : ℕ} (ϖ : Fˣ) (w : Equiv.Perm (Fin r))
    (χ : Fin r → Fin r → Fˣ →* ℂˣ) : AddMonoidAlgebra ℂ (Fin r → ℤ) :=
  ∏ ij ∈ permutationInversions r w, kpRootEulerFactorPolynomial n ϖ (χ ij.1 ij.2) ij.1 ij.2

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Evaluating the product supplies the regularizer at the actual twisted root characters. -/
theorem kpRegularizingPolynomial_eval (w : Equiv.Perm (Fin r))
    (χ : Fin r → Fin r → Fˣ →* ℂˣ) (z : Fin r → ℂˣ) :
    finiteLaurentEvaluation z (kpRegularizingPolynomial n ϖ w χ) =
      kpIntertwiningRegularizingFactor ϖ w
        (fun i j => χ i j * character hϖ (z i ^ n / z j ^ n)) := by
  simp only [kpRegularizingPolynomial, map_prod, kpRootEulerFactorPolynomial_eval hϖ,
    kpIntertwiningRegularizingFactor]

end Langlands.KazhdanPatterson
