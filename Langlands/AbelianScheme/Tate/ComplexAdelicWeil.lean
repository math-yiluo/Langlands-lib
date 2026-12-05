import Langlands.AbelianScheme.ComplexAdelicPeriod
import Langlands.AbelianScheme.ComplexPolarizationRiemannStatement
import Langlands.AbelianScheme.Tate.ComplexTwistBasis
import Langlands.AbelianScheme.Tate.WeilAlongHom0

/-! # The finite-adelic comparison of complex Riemann and Weil forms -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

open Global Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme

local notation "P" => (fun _ : ℕ => True)
local notation "Af" => FiniteAdeles ℚ
local notation "ZR" => ProfiniteIntegerRing
set_option quotPrecheck false in
local notation "R" => Γ(complexTest.left, ⊤)

/-- The basis of the actual Tate twist over the geometric point determined
by the chosen complex exponential roots of unity. -/
def complexGeometricExponentialBasis (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ZR ≃ₗ[ZR] TateTwist.Divisibility.Full R :=
  (TateTwist.Divisibility.complexExponentialIntegralBasis ε hε).trans
    (TateTwist.Divisibility.fullLinearEquiv P
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm)

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
  (hA : HasDualScheme A) (geometry : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluation : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometry preservation MA
  evaluation stability composition unitCoherence associativity comparison symmetry
local notation "integralAlong" => integralWeilAlongHomBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometry MA evaluation
  compatibility complexTest
local notation "adelicAlong" => adelicWeilAlongHomBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometry MA evaluation
  compatibility complexTest
local notation "finiteValue" => complexPolarizationWeilValue preservation composition
  unitCoherence associativity comparison symmetry stability A u hA geometry MA evaluation

/-- The finite root formula identifies the actual integral Weil pairing on
periods, evaluated in the exponential basis of the full Tate twist. -/
theorem integralWeil_periodTateMap (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (lam : A ⟶ DA)
    (B : LinearMap.BilinForm ℤ u.periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : u.periodLattice),
      finiteValue lam n hn x y = TateTwist.Divisibility.complexExponentialRoot ε n ^ B x y)
    (x y : u.periodLattice) :
    integralAlong lam P (u.periodTateMap x) (u.periodTateMap y) =
      complexGeometricExponentialBasis ε hε (B x y : ZR) := by
  let e := TateTwist.Divisibility.fullLinearEquiv P
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv
  have hr : e (complexGeometricExponentialBasis ε hε (B x y : ZR)) =
      B x y • TateTwist.Divisibility.complexExponentialGenerator ε hε := by
    change e (e.symm (TateTwist.Divisibility.complexExponentialIntegralBasis ε hε
      (B x y : ZR))) = _
    rw [e.apply_symm_apply, ← mul_one (B x y : ZR), ← smul_eq_mul, map_smul,
      TateTwist.Divisibility.complexExponentialIntegralBasis_one,
      TateTwist.Divisibility.full_intCast_smul]
  apply e.injective
  rw [hr]
  apply Subtype.ext
  funext n
  change TateTwist.Divisibility.evaluation ℂ P n (e _) =
    TateTwist.Divisibility.evaluation ℂ P n
      ((B x y : ℤ) • TateTwist.Divisibility.complexExponentialGenerator ε hε)
  rw [map_zsmul]
  apply rootsOfUnity.coe_injective
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (Additive.toMul (TateTwist.Divisibility.evaluation R P n
        (integralAlong lam P (u.periodTateMap x) (u.periodTateMap y)))).val.val =
    ((Additive.toMul (TateTwist.Divisibility.evaluation ℂ P n
      (TateTwist.Divisibility.complexExponentialGenerator ε hε))) ^ (B x y)).val.val
  rw [show ∀ z : rootsOfUnity n.val ℂ, (z ^ (B x y)).val.val = z.val.val ^ (B x y) by
    intro z
    rw [Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val],
    TateTwist.Divisibility.complexExponentialGenerator_value]
  change finiteValue lam n.val n.property.1 x y = _
  exact hB n.val n.property.1 x y

/-- In the exponential basis of the rational twist, the actual adelic Weil
pairing is the scalar extension of the period form. -/
theorem adelicWeil_adelicPeriodEquiv (h : RationalProfiniteIntegerAdeleComparison)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (lam : A ⟶ DA)
    (B : LinearMap.BilinForm ℤ u.periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : u.periodLattice),
      finiteValue lam n hn x y = TateTwist.Divisibility.complexExponentialRoot ε n ^ B x y)
    (v w : Af ⊗[ℤ] u.periodLattice) :
    letI := TateTwist.Divisibility.finiteAdeleModule R P h
    adelicAlong lam P h (u.adelicPeriodEquiv h v) (u.adelicPeriodEquiv h w) =
      TateTwist.Divisibility.finiteAdeleBasisOf h (complexGeometricExponentialBasis ε hε)
        (B.baseChange Af v w) := by
  letI := TateTwist.Divisibility.finiteAdeleModule R P h
  letI := Tate.finiteAdeleModule A complexTest P h
  let b := TateTwist.Divisibility.finiteAdeleBasisOf h (complexGeometricExponentialBasis ε hε)
  let W := adelicAlong lam P h
  change W (u.adelicPeriodEquiv h v) (u.adelicPeriodEquiv h w) = b (B.baseChange Af v w)
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    induction w using TensorProduct.inductionOn with
    | tmul c y =>
      let xR := GroupScheme.Tate.toRational A.toGrp complexTest P (u.periodTateMap x)
      let yR := GroupScheme.Tate.toRational A.toGrp complexTest P (u.periodTateMap y)
      change W (a • xR) (c • yR) = _
      rw [W.map_smul a xR, LinearMap.smul_apply, (W xR).map_smul c yR, smul_smul,
        LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
        mul_comm (algebraMap ℤ Af (B x y)) (a * c),
        ← smul_eq_mul (a * c) (algebraMap ℤ Af (B x y)), map_smul b (a * c)]
      congr 1
      dsimp only [W, xR, yR]
      rw [adelicWeilAlongHomBilinearMap_apply, rationalWeilAlongHomBilinearMap_toRational,
        integralWeil_periodTateMap preservation composition unitCoherence associativity comparison
          symmetry stability compatibility u hA geometry MA evaluation ε hε lam B hB]
      have hz : (RationalProfiniteIntegerAdeleComparison.integralEquiv h
          (B x y : ZR) : Af) = algebraMap ℤ Af (B x y) := by
        rw [map_intCast, eq_intCast (algebraMap ℤ Af)]
        norm_cast
      rw [← hz]
      exact (TateTwist.Divisibility.finiteAdeleBasisOf_integral h
        (complexGeometricExponentialBasis ε hε) (B x y : ZR)).symm
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

private theorem baseChange_form_cancelBaseChange {V : Type*} [AddCommGroup V] [Module ℤ V]
    (B : LinearMap.BilinForm ℤ V) (x y : Af ⊗[ℚ] (ℚ ⊗[ℤ] V)) :
    B.baseChange Af (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ Af Af V x)
        (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ Af Af V y) =
      (B.baseChange ℚ).baseChange Af x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b y =>
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx, hx']
      | tmul q x =>
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
        | tmul r y =>
          simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, map_mul]
          rw [← IsScalarTower.algebraMap_apply ℤ ℚ Af]
          ring

/-- In rational period coordinates the actual Weil pullback extends the
rational Riemann form to the actual finite adeles. -/
theorem adelicWeil_adelicRationalPeriodEquiv (h : RationalProfiniteIntegerAdeleComparison)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (lam : A ⟶ DA)
    (B : LinearMap.BilinForm ℤ u.periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : u.periodLattice),
      finiteValue lam n hn x y = TateTwist.Divisibility.complexExponentialRoot ε n ^ B x y)
    (v w : Af ⊗[ℚ] (ℚ ⊗[ℤ] u.periodLattice)) :
    letI := TateTwist.Divisibility.finiteAdeleModule R P h
    adelicAlong lam P h (u.adelicRationalPeriodEquiv h v) (u.adelicRationalPeriodEquiv h w) =
      TateTwist.Divisibility.finiteAdeleBasisOf h (complexGeometricExponentialBasis ε hε)
        ((B.baseChange ℚ).baseChange Af v w) := by
  simpa only [ComplexExponential.adelicRationalPeriodEquiv, LinearEquiv.trans_apply,
    baseChange_form_cancelBaseChange] using
    adelicWeil_adelicPeriodEquiv preservation composition unitCoherence associativity comparison
      symmetry stability compatibility u hA geometry MA evaluation h ε hε lam B hB
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ Af Af u.periodLattice v)
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ Af Af u.periodLattice w)

end Langlands.AbelianScheme
