import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffJets
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

/-! # Characteristic differential equations of the chamber cutoff transform -/

open Function Langlands.Analysis MeasureTheory MeasureTheory.Measure MvPolynomial Set TopologicalSpace
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Dual" => A →L[ℝ] ℝ
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

private theorem sum_iteratedFDeriv_cutoffTransform_eq
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (ℓ : Dual) (hℓ : ℓ ∈ unitaryLiePositiveDualCone p)
    {σ : Type*} [Fintype σ] (c : σ → ℂ) (j : ℕ) (v : σ → Fin j → Dual) (F : Tests)
    (hF : EqOn F (fun X => (∑ s, c s * ∏ a, (v s a X : ℂ)) * iteratedDeriv j φ (ℓ X))
      (unitaryLiePositiveCone p)) :
    (∑ s, c s * iteratedFDeriv ℝ j (unitaryLieChamberCutoffTransform μ w φ) ℓ (v s)) =
      unitaryLieChamberCollisionDistribution μ w F := by
  have hs (s : σ) : ContDiff ℝ ∞ (fun X => ∏ a, (v s a X : ℂ)) :=
    contDiff_prod fun a _ => Complex.ofRealCLM.contDiff.comp (v s a).contDiff
  choose H hH using fun s => exists_unitaryLieCutoffAmplitudeTest φ ℓ hℓ (hs s) j
  let T := unitaryLieChamberCollisionDistribution μ w
  calc
    _ = T (∑ s, c s • H s) := by
      simp only [_root_.map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun s _ => congrArg (c s * ·)
        (iteratedFDeriv_unitaryLieChamberCutoffTransform_eq μ w hw hθ φ ℓ hℓ j (v s) (H s) (hH s))
    _ = T F := by
      apply unitaryLieChamberCollisionDistribution_eq_of_eqOn_positiveCone μ w hw hθ
      intro X hX
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hF hX]
      dsimp only
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by rw [hH s hX]; simp [mul_assoc]

private theorem monomialLength {σ : Type*} {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : P.IsHomogeneous j) (d : P.support) :
    d.val.toMultiset.toList.length = j := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  exact (hP.degree_eq_sum_deg_support d.property).symm

private def monomialVariable {σ : Type*} {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : P.IsHomogeneous j) (d : P.support) (r : Fin j) : σ :=
  d.val.toMultiset.toList.get (r.cast (monomialLength hP d).symm)

private theorem prod_monomialVariable {σ M : Type*} [CommMonoid M]
    {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : P.IsHomogeneous j) (d : P.support) (z : σ → M) :
    (∏ r, z (monomialVariable hP d r)) = d.val.prod (fun a m => z a ^ m) := by
  let L := d.val.toMultiset.toList
  calc
    _ = ∏ r : Fin L.length, z (L.get r) :=
      Equiv.prod_comp (finCongr (monomialLength hP d).symm) (fun r => z (L.get r))
    _ = (L.map z).prod := by
      rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
      rfl
    _ = _ := by
      rw [show L = d.val.toMultiset.toList from rfl, Multiset.prod_map_toList, Finsupp.toMultiset_map,
        Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)]

/-- Substitute real covector derivatives for the variables of a homogeneous
complex polynomial. Each monomial evaluates one mixed derivative. -/
def unitaryLieCutoffHomogeneousDerivative {σ : Type*} {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : P.IsHomogeneous j) (v : σ → Dual) (f : Dual → ℂ) (ℓ : Dual) : ℂ :=
  ∑ d : P.support, P.coeff d * iteratedFDeriv ℝ j f ℓ (v ∘ monomialVariable hP d)

/-- A homogeneous differential symbol acts on a chamber cutoff by
multiplying its differentiated scalar test by the evaluated symbol. -/
theorem unitaryLieCutoffHomogeneousDerivative_eq
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (ℓ : Dual) (hℓ : ℓ ∈ unitaryLiePositiveDualCone p)
    {σ : Type*} {P : MvPolynomial σ ℂ} {j : ℕ} (hP : P.IsHomogeneous j) (v : σ → Dual)
    (F : Tests)
    (hF : EqOn F (fun X => MvPolynomial.eval (fun a => (v a X : ℂ)) P * iteratedDeriv j φ (ℓ X))
      (unitaryLiePositiveCone p)) :
    unitaryLieCutoffHomogeneousDerivative hP v (unitaryLieChamberCutoffTransform μ w φ) ℓ =
      unitaryLieChamberCollisionDistribution μ w F := by
  apply sum_iteratedFDeriv_cutoffTransform_eq μ w hw hθ φ ℓ hℓ (fun d : P.support => P.coeff d)
    j (fun d => v ∘ monomialVariable hP d) F
  intro X hX
  rw [hF hX]
  dsimp only
  congr 1
  rw [MvPolynomial.eval_eq, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun d _ => congrArg (P.coeff d * ·)
    (prod_monomialVariable hP d (fun a => (v a X : ℂ))).symm

local notation "Entry" => Fin n × Fin n
local notation "EntryPart" => Entry × Bool

private local instance : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A

private def unitaryLieEntry (i : ι) (ab : Entry) : A →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X i ab.1 ab.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The imaginary entry covector at `true` and the real entry covector
at `false` for the specified factor and matrix entry. -/
def unitaryLieEntryCovector (i : ι) (ab : EntryPart) : Dual :=
  if ab.2 then Complex.imCLM.comp (unitaryLieEntry i ab.1)
  else Complex.reCLM.comp (unitaryLieEntry i ab.1)

private def imaginaryShiftEntry (ab : Entry) : MvPolynomial EntryPart ℂ :=
  MvPolynomial.X (ab, true) - MvPolynomial.C Complex.I * MvPolynomial.X (ab, false)

/-- The characteristic coefficient of `-I • X`, written in real and
imaginary entry variables of a factor. -/
def unitaryLieDualCharpolySymbol (n : ℕ) (k : ℕ) : MvPolynomial ((Fin n × Fin n) × Bool) ℂ :=
  MvPolynomial.aeval (imaginaryShiftEntry (n := n)) ((Matrix.charpoly.univ ℂ (Fin n)).coeff k)

theorem unitaryLieDualCharpolySymbol_isHomogeneous (k : Fin n) :
    (unitaryLieDualCharpolySymbol n k).IsHomogeneous (n - (k : ℕ)) := by
  have hsum : (k : ℕ) + (n - (k : ℕ)) = Fintype.card (Fin n) := by
    rw [Fintype.card_fin, Nat.add_sub_of_le k.isLt.le]
  have h := Matrix.charpoly.univ_coeff_isHomogeneous ℂ (Fin n) (k : ℕ) (n - k) hsum
  have hs (ab : Entry) : (imaginaryShiftEntry ab).IsHomogeneous 1 :=
    (isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)
  simpa only [unitaryLieDualCharpolySymbol, one_mul] using h.aeval imaginaryShiftEntry hs

theorem eval_unitaryLieDualCharpolySymbol (i : ι) (k : ℕ) (X : A) :
    MvPolynomial.eval (fun ab => (unitaryLieEntryCovector i ab X : ℂ))
      (unitaryLieDualCharpolySymbol n k) = unitaryLieCharpolyCoeff i k X := by
  let e (ab : EntryPart) : ℂ := unitaryLieEntryCovector i ab X
  let a (ab : Entry) := (-Complex.I : ℂ) * X i ab.1 ab.2
  have h :
      (MvPolynomial.aeval e : MvPolynomial EntryPart ℂ →ₐ[ℂ] ℂ).comp
        (MvPolynomial.aeval imaginaryShiftEntry) = MvPolynomial.aeval a := by
    ext ab
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, imaginaryShiftEntry, map_sub, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
    change (↑(X i ab.1 ab.2).im : ℂ) - Complex.I * ↑(X i ab.1 ab.2).re = _
    apply Complex.ext <;> simp [a, Complex.mul_re, Complex.mul_im]
  change ((MvPolynomial.aeval e).comp (MvPolynomial.aeval imaginaryShiftEntry))
      ((Matrix.charpoly.univ ℂ (Fin n)).coeff k) = _
  rw [h, MvPolynomial.aeval_eq_eval, MvPolynomial.eval, Matrix.charpoly.univ_coeff_eval₂Hom]
  rfl

/-- The constant-coefficient operator whose symbol is a nonleading
characteristic coefficient of `-I • X`. -/
def unitaryLieDualCharpolyDerivative (i : ι) (k : Fin n) (f : Dual → ℂ) (ℓ : Dual) : ℂ :=
  unitaryLieCutoffHomogeneousDerivative (unitaryLieDualCharpolySymbol_isHomogeneous k)
    (unitaryLieEntryCovector i) f ℓ

/-- The characteristic equations allow any derivative directions agreeing
with the entry covectors on the positive cone. -/
theorem unitaryLieCutoffHomogeneousDerivative_charpoly_eq_zero
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (ℓ : Dual) (hℓ : ℓ ∈ unitaryLiePositiveDualCone p)
    (i : ι) (k : Fin n) (v : EntryPart → Dual)
    (hv : ∀ a, EqOn (v a) (unitaryLieEntryCovector i a) (unitaryLiePositiveCone p)) :
    unitaryLieCutoffHomogeneousDerivative (unitaryLieDualCharpolySymbol_isHomogeneous k) v
      (unitaryLieChamberCutoffTransform μ w φ) ℓ = 0 := by
  obtain ⟨H, hH⟩ := exists_unitaryLieCutoffAmplitudeTest φ ℓ hℓ
    (contDiff_const (c := (1 : ℂ))) (n - (k : ℕ))
  let F := unitaryLieCharpolyMultiplierTest i k H
  have hF : EqOn F (fun X => MvPolynomial.eval (fun ab => (v ab X : ℂ))
      (unitaryLieDualCharpolySymbol n k) * iteratedDeriv (n - (k : ℕ)) φ (ℓ X))
      (unitaryLiePositiveCone p) := by
    intro X hX
    change unitaryLieCharpolyCoeff i k X * H X = _
    rw [hH hX]
    dsimp only
    rw [one_mul, ← eval_unitaryLieDualCharpolySymbol]
    exact congrArg (fun z : EntryPart → ℂ => MvPolynomial.eval z
      (unitaryLieDualCharpolySymbol n k) * iteratedDeriv (n - (k : ℕ)) φ (ℓ X))
      (funext fun a => congrArg Complex.ofReal (hv a hX).symm)
  rw [unitaryLieCutoffHomogeneousDerivative_eq μ w hw hθ φ ℓ hℓ _ _ F hF]
  exact unitaryLieChamberCollisionValue_charpolyMultiplierTest μ w i k H

/-- Nonleading characteristic-coefficient operators annihilate the cutoff
transform in a sign-aligned chamber. -/
theorem unitaryLieDualCharpolyDerivative_cutoffTransform_eq_zero
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (ℓ : Dual) (hℓ : ℓ ∈ unitaryLiePositiveDualCone p)
    (i : ι) (k : Fin n) :
    unitaryLieDualCharpolyDerivative i k (unitaryLieChamberCutoffTransform μ w φ) ℓ = 0 :=
  unitaryLieCutoffHomogeneousDerivative_charpoly_eq_zero μ w hw hθ φ ℓ hℓ i k
    (unitaryLieEntryCovector i) (fun _ _ _ => rfl)

end

end Langlands.RealReductive
