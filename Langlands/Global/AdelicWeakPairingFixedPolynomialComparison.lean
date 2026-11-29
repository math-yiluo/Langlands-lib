import Langlands.Global.AdelicWeakPairingConeIdentification
import Langlands.Global.AdelicSquareIntegrableInducedSubmodule

/-! # Comparison of a weak pairing with fixed component polynomials -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "Param" => ComplexCharacterParameter F (fam.P Q)
local notation "Roots" => fam.relativeSimpleRoots Q
local notation "Form" => (AdelicGroupPoints F G → ℂ)
local notation "Integ" => fam.squareIntegrablePairingIntegrand K Q
local notation "Slice" => fam.squareIntegrablePairingMeasure K hK.isCompact Q
local notation "Pair" => fam.normalizedPairing K hK.isCompact Q

attribute [local instance] isClosedImmersion_p

private theorem normalizedPairing_smul_sum_components {Index : Type*} [Fintype Index]
    (x : AdelicGroupPoints F (fam.P Q)) (a : ℂ) (u : Form) (component : Index → Form)
    (hInt : ∀ j, Integrable (Integ x u (component j)) Slice) :
    Integrable (Integ x (a • u) (∑ j, component j)) Slice ∧
    Pair x (a • u) (∑ j, component j) = a * ∑ j, Pair x u (component j) := by
  have hFun : Integ x (a • u) (∑ j, component j) = fun z => a * ∑ j, Integ x u (component j) z := by
    funext z
    simp only [squareIntegrablePairingIntegrand, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_sum]
    rw [mul_assoc, Finset.mul_sum]
  refine ⟨hFun ▸ (integrable_finsetSum Finset.univ (fun j _ => hInt j)).const_mul a, ?_⟩
  simp only [normalizedPairing, hFun, integral_const_mul, integral_finsetSum _ (fun j _ => hInt j),
    ← Finset.mul_sum]
  ring

private theorem regularizedOrthantTerm_smul {Index : Type*} [Fintype Index]
    (b : Index → ℝ) (z : Index → ℂ) (a : ℂ) (p : MvPolynomial Index ℂ) :
    regularizedOrthantTerm b (a • p) z = a * regularizedOrthantTerm b p z := by
  let shift := (MvPolynomial.aeval (R := ℂ) (fun i =>
    MvPolynomial.X i + MvPolynomial.C (b i : ℂ))).toLinearMap
  let integral : MvPolynomial Index ℂ →ₗ[ℂ] ℂ :=
    (Finsupp.linearCombination ℂ fun k : Index →₀ ℕ => ∏ i, orthantFactor (k i) (z i)).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  change Complex.exp _ * integral (shift (a • p)) = a * (Complex.exp _ * integral (shift p))
  rw [map_smul, map_smul, smul_eq_mul]
  ring

variable {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Induced" =>
  IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p Q) (fam.iU Q) (fam.l Q)

/-- Component polynomials giving the individual normalized slice pairings also give the
regularized cone integral of any expansion of the same weak pairing at the identity central
translate. The inducing vectors may carry scalar coefficients and their twist parameters may
coincide. -/
def WeakPairingFixedPolynomialComparisonStatement : Prop :=
  let hKQ := fam.isIwasawaCompact_index hK Q
  ∀ {r m : ℕ} (v : Fin r → Form) (component : Fin m → Form)
    (eta : Fin r → Param) (freq : Fin m → Param) (coef : Fin r → ℂ)
    (poly : Fin r → Fin m → MvPolynomial Roots ℂ)
    (E Φ EQ : Form) (expansion : ∀ J, fam.UnitaryPairingExpansion J),
    fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1 E Φ expansion →
    fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q E EQ →
    fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q Φ (∑ j, component j) →
    (∀ i, Induced (v i)) →
    fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc Q
      (EQ - ∑ i, coef i • hKQ.parameterTwist (v i) (eta i)) →
    (expansion Q).IsRegular →
    (∀ i j, parameterRealPart F (fam.P Q) (eta i - freq j) = 0) →
    (∀ i j α, fam.corootValue Q (eta i - freq j) α ≠ 0) →
    (∀ (i : Fin r) (j : Fin m) (x : fam.positiveSplitComponent Q) (c : Roots → ℝ),
      characterLog F (fam.P Q) x.val = ∑ α, c α • fam.relativeCoroot Q α →
      Integrable (Integ x.val (hKQ.parameterTwist (v i) (eta i)) (component j)) Slice ∧
      Pair x.val (hKQ.parameterTwist (v i) (eta i)) (component j) =
        Complex.exp (∑ α, (c α : ℂ) * fam.corootValue Q (eta i - freq j) α) *
          (poly i j).eval (fun α => (c α : ℂ))) →
    ∀ T : V fam.T, (expansion Q).regularizedConeIntegral T = ∑ i, ∑ j, coef i *
      regularizedOrthantTerm (fam.weightCoordinate Q T) (poly i j) (fam.corootValue Q (eta i - freq j))

set_option maxHeartbeats 1300000 in
theorem weakPairingFixedPolynomialComparison :
    fam.WeakPairingFixedPolynomialComparisonStatement Q hK rho hsmooth hcalc := by
  intro r m v component eta freq coef poly E Φ EQ expansion hExpansion hE hΦ hv hOrth
    hRegular hRealPart hCoroot hTerms T
  let hKQ := fam.isIwasawaCompact_index hK Q
  have hCentre (f : Form) : fam.centralTranslate 1 f = f := by
    funext g
    simp [centralTranslate, centralPoint]
  let wave (i : Fin r) := hKQ.parameterTwist (v i) (eta i)
  let u (i : Fin r) := coef i • v i
  have hTwist (i : Fin r) : hKQ.parameterTwist (u i) (eta i) = coef i • wave i := by
    funext g
    simp only [u, wave, IsIwasawaCompact.parameterTwist, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hInduced (i : Fin r) (_ : i ∈ Finset.univ) : Induced (u i) :=
    (squareIntegrableInducedForms (fam.p Q) (fam.l Q) hK.isCompact rho hsmooth hcalc
      (fam.iU Q)).smul_mem (coef i) (hv i)
  have hOrth' : fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc Q
      (EQ - ∑ i ∈ Finset.univ, hKQ.parameterTwist (u i) (eta i)) := by
    simp only [hTwist, wave]
    exact hOrth
  let label (ij : Fin r × Fin m) := eta ij.1 - freq ij.2
  let scaled (ij : Fin r × Fin m) := coef ij.1 • poly ij.1 ij.2
  have hMatch := fam.weakConstantTerm_regularizedConeIntegral_eq (Q := Q) rho hsmooth hcalc hK 1
    E Φ EQ (∑ j, component j) expansion Finset.univ eta u Finset.univ label scaled
    hExpansion hE hΦ hInduced hOrth' hRegular (fun ij _ => hRealPart ij.1 ij.2)
    (fun ij _ => hCoroot ij.1 ij.2)
  rw [hMatch _ T, Fintype.sum_prod_type]
  · simp only [label, scaled, regularizedOrthantTerm_smul]
  · intro x hx c hlog
    let y : fam.positiveSplitComponent Q := ⟨x, hx⟩
    have hSlice (i : Fin r) := fam.normalizedPairing_smul_sum_components Q hK x (coef i) (wave i)
      component (fun j => (hTerms i j y c hlog).1)
    simp only [hCentre, hTwist]
    refine ⟨fun i _ => (hSlice i).1, ?_⟩
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hSlice i).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hTerms i j y c hlog).2]
    change coef i * (_ * _) = _ *
      (MvPolynomial.aeval (fun α : Roots => (c α : ℂ))).toLinearMap (coef i • poly i j)
    rw [map_smul, smul_eq_mul]
    simp only [label, AlgHom.toLinearMap_apply, MvPolynomial.aeval_eq_eval]
    ring

end Langlands.Global.StandardParabolicFamily
