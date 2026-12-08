import Langlands.Shimura.Unitary.UnitaryPositionPolynomialStatement
import Mathlib.Algebra.Polynomial.Roots

/-! # Weyl symmetry of the normalized position polynomial -/

noncomputable section

open NumberField Polynomial
open scoped Polynomial

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global.AdelicFunctoriality KottwitzUnramified SatakeAlgebra

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : Langlands.Global.FinitePlace ℚ} {n : ℕ}

local notation "Λ" => localCocharacters E K p n
local notation "W" => localWeylGroup E K p n
local notation "R" => AddMonoidAlgebra ℂ Λ

private theorem weylAct_injective (s : W) : Function.Injective (weylAct s) := by
  intro m l h
  have h' := congrArg (weylAct s⁻¹) h
  simpa only [← weylAct_mul, inv_mul_cancel, weylAct_one] using h'

omit [NumberField E] in
private theorem chartWeylFactor_add (s : W) (m l : Λ) :
    chartWeylFactor s (m + l) = chartWeylFactor s m * chartWeylFactor s l := by
  rw [chartWeylFactor, chartWeylFactor, chartWeylFactor, ← zpow_add]
  congr 1
  simp only [weylExponent, show (m + l).1.1 = m.1.1 + l.1.1 from rfl, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]

private def chartWeylAlgebraMap (s : W) : R →ₐ[ℂ] R :=
  AddMonoidAlgebra.lift ℂ R Λ
    { toFun := fun m => AddMonoidAlgebra.single (weylAct s m.toAdd)
        (chartWeylFactor s m.toAdd : ℂ)
      map_one' := by
        have h : weylAct s (0 : Λ) = 0 := Subtype.ext rfl
        simp [h, chartWeylFactor, weylExponent, AddMonoidAlgebra.one_def]
      map_mul' := fun m l => by
        have h : weylAct s (m * l).toAdd = weylAct s m.toAdd + weylAct s l.toAdd :=
          Subtype.ext rfl
        simp only [h, AddMonoidAlgebra.single_mul_single, ← Units.val_mul]
        rw [show (m * l).toAdd = m.toAdd + l.toAdd from rfl, chartWeylFactor_add] }

omit [NumberField E] in
private theorem chartWeylAlgebraMap_single (s : W) (l : Λ) (z : ℂ) :
    chartWeylAlgebraMap s (AddMonoidAlgebra.single l z) =
      AddMonoidAlgebra.single (weylAct s l) ((chartWeylFactor s l : ℂ) * z) := by
  simp [chartWeylAlgebraMap, mul_comm]

private theorem chartWeylAlgebraMap_coeff (s : W) (Q : R) (l : Λ) :
    (chartWeylAlgebraMap s Q).coeff (weylAct s l) = (chartWeylFactor s l : ℂ) * Q.coeff l := by
  classical
  induction Q using AddMonoidAlgebra.induction_on with
  | of m =>
      change (chartWeylAlgebraMap s (AddMonoidAlgebra.single m 1)).coeff (weylAct s l) =
        (chartWeylFactor s l : ℂ) * (AddMonoidAlgebra.single m 1).coeff l
      by_cases h : m = l
      · subst m
        simp [chartWeylAlgebraMap_single]
      · have hs : weylAct s m ≠ weylAct s l := fun he => h (weylAct_injective s he)
        simp [chartWeylAlgebraMap_single, h, hs]
  | add Q Q' hQ hQ' =>
      simp [AddMonoidAlgebra.coeff_add, hQ, hQ', mul_add]
  | smul z Q hQ =>
      simp [AddMonoidAlgebra.coeff_smul, hQ, mul_left_comm]

private theorem unitaryPositionFactor_weyl (s : W) (w : FinitePlacesAbove K p) (k : Fin n) :
    chartWeylFactor s (positionCocharacter E p n w k) * unitaryPositionFactor w k =
      unitaryPositionFactor w (s.1 w k) := by
  simp only [chartWeylFactor, unitaryPositionFactor, ← zpow_add]
  congr 1
  rw [weylExponent_positionCocharacter]
  ring

private theorem unitaryPositionPolynomial_coeff_twisted
    (w : FinitePlacesAbove K p) (j : ℕ) :
    HasTwistedCoefficients weylAct chartWeylFactor
      (unitaryCocharacterAlgebraInclusion ((unitaryPositionPolynomial E n w).coeff j)) := by
  classical
  intro s l
  let P := (unitaryPositionPolynomial E n w).map
    (unitaryCocharacterAlgebraInclusion (E := E)).toRingHom
  have h : P.map (chartWeylAlgebraMap s).toRingHom = P := by
    simp only [P, unitaryPositionPolynomial, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    have hsingle (k : Fin n) :
        unitaryCocharacterAlgebraInclusion
            (AddMonoidAlgebra.single
              ⟨positionCocharacter E p n w k, positionCocharacter_snd (E := E) w k⟩
              (unitaryPositionFactor w k : ℂ)) =
          AddMonoidAlgebra.single (positionCocharacter E p n w k) (unitaryPositionFactor w k : ℂ) :=
      AddMonoidAlgebra.mapDomain_single
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hsingle,
      chartWeylAlgebraMap_single, weylAct_positionCocharacter,
      ← Units.val_mul, unitaryPositionFactor_weyl]
    exact Equiv.prod_comp (s.1 w) (fun k : Fin n =>
      X - C (AddMonoidAlgebra.single (positionCocharacter E p n w k) (unitaryPositionFactor w k : ℂ)))
  have hj : chartWeylAlgebraMap s (P.coeff j) = P.coeff j := by
    simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
      congrArg (fun Q => Q.coeff j) h
  have hcoeff := chartWeylAlgebraMap_coeff s (P.coeff j) l
  rw [hj] at hcoeff
  simpa only [P, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hcoeff

variable {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n} (c : UnramifiedChart D.toSecondKindInvolution p n)

private theorem unitaryPositionPolynomial_map
    (ξ : unitaryTorus c →* ℂˣ) (w : FinitePlacesAbove K p) :
    (unitaryPositionPolynomial E n w).map (unitaryCocharacterEvaluation c ξ).toRingHom =
      ∏ k : Fin n, (X - C (unitaryPositionValue c (complexSqrtPrime p) ξ w k : ℂ)) := by
  simp only [unitaryPositionPolynomial, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    unitaryCocharacterEvaluation_single]
  apply Finset.prod_congr rfl
  intro k _
  apply congrArg (fun z : ℂ => X - C z)
  change (unitaryPositionFactor w k : ℂ) * ↑(ξ (unitaryPositionPoint c w k)) =
    ↑(ξ (unitaryPositionPoint c w k)) * (unitaryPositionFactor w k : ℂ)
  exact mul_comm _ _

/-- The normalized position polynomial has twisted Weyl coefficients and the stated
character evaluation. -/
theorem unitaryPositionPolynomial_properties : UnitaryPositionPolynomialStatement c :=
  ⟨unitaryPositionPolynomial_coeff_twisted, unitaryPositionPolynomial_map c⟩

private theorem roots_positionProd (a : Fin n → ℂ) :
    (∏ k : Fin n, (X - C (a k))).roots = (List.ofFn a : Multiset ℂ) := by
  rw [Finset.prod_eq_multiset_prod]
  change (Multiset.map ((fun z : ℂ => X - C z) ∘ a) (Finset.univ.val)).prod.roots = _
  rw [← Multiset.map_map, ← Fin.univ_val_map,
    Polynomial.roots_multiset_prod_X_sub_C]

/-- Agreement on every coefficient of a position polynomial identifies the base-change
eigenvalue multiset at its place. -/
theorem unitaryBaseChangeEigenvalues_eq_of_coeff_eq
    (ξ₁ ξ₂ : unitaryTorus c →* ℂˣ) (w : FinitePlacesAbove K p)
    (h : ∀ j, unitaryCocharacterEvaluation c ξ₁ ((unitaryPositionPolynomial E n w).coeff j) =
      unitaryCocharacterEvaluation c ξ₂ ((unitaryPositionPolynomial E n w).coeff j)) :
    unitaryBaseChangeEigenvalues c ξ₁ w = unitaryBaseChangeEigenvalues c ξ₂ w := by
  have hmap : (unitaryPositionPolynomial E n w).map (unitaryCocharacterEvaluation c ξ₁).toRingHom =
      (unitaryPositionPolynomial E n w).map (unitaryCocharacterEvaluation c ξ₂).toRingHom :=
    Polynomial.ext fun j => by
      simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h j
  rw [unitaryPositionPolynomial_map, unitaryPositionPolynomial_map] at hmap
  have hroots := congrArg Polynomial.roots hmap
  rw [roots_positionProd, roots_positionProd] at hroots
  apply Sym.ext
  apply Multiset.map_injective Units.val_injective
  change Multiset.map Units.val
      (List.ofFn (unitaryPositionValue c (complexSqrtPrime p) ξ₁ w) : Multiset ℂˣ) =
    Multiset.map Units.val
      (List.ofFn (unitaryPositionValue c (complexSqrtPrime p) ξ₂ w) : Multiset ℂˣ)
  rw [Multiset.map_coe, Multiset.map_coe, List.map_ofFn, List.map_ofFn]
  exact hroots

end Langlands.Shimura.CentralSimpleUnitaryData
