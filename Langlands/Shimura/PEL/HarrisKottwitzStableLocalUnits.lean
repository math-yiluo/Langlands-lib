import Langlands.Algebra.UnitConjugacyDescent
import Langlands.Shimura.PEL.HarrisKottwitzFiniteUnitaryTransporter
import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricSide

/-! # Ambient units of locally stable Harris similitudes -/

noncomputable section

open NumberField (InfinitePlace IsTotallyReal IsTotallyComplex RingOfIntegers)
open Langlands.Global (FiniteAdeles FinitePlace FiniteCompletion)
open Langlands.Global.AdelicFunctoriality Langlands.Global.FiniteAlgebraAdelicCoordinates
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

namespace AlgebraInvolution

variable {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  {k L : Type*} [Field k] [Field L]
  [Algebra ℚ k] [Algebra ℚ L] [Algebra k L] [IsScalarTower ℚ k L]

private theorem multiplier_eq_of_isConj_pointsMap {x y : σ.Points k}
    (h : IsConj (σ.pointsMap (IsScalarTower.toAlgHom ℚ k L) x)
      (σ.pointsMap (IsScalarTower.toAlgHom ℚ k L) y)) :
    Points.multiplier σ k x = Points.multiplier σ k y := by
  have hm := (Points.multiplier σ L).map_isConj h
  rw [isConj_iff_eq, pointsMap_multiplier, pointsMap_multiplier] at hm
  exact Units.map_injective (algebraMap k L).injective hm

private theorem underlyingUnit_isConj_of_isConj_pointsMap [Infinite k] [Module.Finite ℚ A]
    {x y : σ.Points k}
    (h : IsConj (σ.pointsMap (IsScalarTower.toAlgHom ℚ k L) x)
      (σ.pointsMap (IsScalarTower.toAlgHom ℚ k L) y)) :
    IsConj ((σ.baseChange k).underlyingUnit x) ((σ.baseChange k).underlyingUnit y) := by
  let e := baseChangeTowerEquiv ℚ k L A
  let i : (k ⊗[ℚ] A)ˣ →* (L ⊗[k] (k ⊗[ℚ] A))ˣ :=
    Units.map Algebra.TensorProduct.includeRight.toMonoidHom
  let π := (Units.map e.toMonoidHom).comp (σ.baseChange L).underlyingUnit
  have hπ (z : σ.Points k) :
      π (σ.pointsMap (IsScalarTower.toAlgHom ℚ k L) z) = i ((σ.baseChange k).underlyingUnit z) := by
    apply Units.ext
    let a : k ⊗[ℚ] A := ((σ.baseChange k).underlyingUnit z : k ⊗[ℚ] A)
    change e (changeCoefficients (IsScalarTower.toAlgHom ℚ k L) a) = (1 ⊗ₜ[k] a)
    clear_value a
    induction a using TensorProduct.inductionOn with
    | tmul r a =>
      rw [changeCoefficients_tmul, baseChangeTowerEquiv_tmul]
      change (algebraMap k L r) ⊗ₜ[k] ((1 : k) ⊗ₜ[ℚ] a) = _
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        TensorProduct.smul_tmul']
      change (1 : L) ⊗ₜ[k] ((r * 1) ⊗ₜ[ℚ] a) = _
      rw [mul_one]
    | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.tmul_add]
  have : Module.Finite k (k ⊗[ℚ] A) :=
    Module.Finite.of_basis ((Module.finBasis ℚ A).baseChange k)
  have hc := π.map_isConj h
  rw [hπ, hπ] at hc
  exact isConj_of_isConj_tensorProduct (k := k) (L := L) (A := k ⊗[ℚ] A) hc

end AlgebraInvolution

namespace CentralSimpleUnitaryData

open AlgebraInvolution CentralSimple KottwitzGlobal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "s" => D.rationalInvolution
local notation "Af" => FiniteAdeles ℚ
local notation "sAf" => (s).baseChange Af
local notation "sR" => (s).baseChange ℝ
local notation "atReal" => (s).diagonalPoints ℝ
local notation "atFinite" => (s).finiteAdelicDiagonal
local notation "pUnit" v:max x:max => finiteCompletionUnit v ((sAf).underlyingUnit x)
local notation "rUnit" v:max x:max => D.realCompletionUnit v ((sR).underlyingUnit x)
local notation "g" => (s).underlyingUnit
local notation "below" v:max => IsDedekindDomain.HeightOneSpectrum.under (RingOfIntegers ℚ) v

-- Use the completion and closure algebra structures of `finiteLocalMap`
-- and `HasStableLocalComponents` when forming rational scalar extensions.
local instance (priority := 2000) (p : FinitePlace ℚ) : Algebra ℚ (FiniteCompletion ℚ p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ p

local instance (priority := 2000) (p : FinitePlace ℚ) :
    Algebra ℚ (AlgebraicClosure (FiniteCompletion ℚ p)) :=
  AlgebraicClosure.instAlgebra (FiniteCompletion ℚ p)

omit [IsTotallyReal E] [Module.Finite ℚ A] in
private def finiteCompletionMap (v : FinitePlace E) :
    FiniteCompletion ℚ (below v) →ₐ[ℚ] FiniteCompletion E v where
  toRingHom := FiniteExtension.completionMap (below v) v
  commutes' r := by
    change FiniteExtension.completionMap (below v) v
      (algebraMap ℚ (FiniteCompletion ℚ (below v)) r) = _
    rw [FiniteExtension.completionMap_coe, ← IsScalarTower.algebraMap_apply ℚ E]

/-- The map from the rational local tensor algebra to the tensor algebra at a
place of the totally real field above it. -/
def finiteCompletionTensorMap (v : FinitePlace E) :
    FiniteCompletion ℚ (below v) ⊗[ℚ] A →ₐ[ℚ] FiniteCompletion E v ⊗[E] A :=
  (Algebra.TensorProduct.mapOfCompatibleSMul E ℚ ℚ (FiniteCompletion E v) A).comp
    (AlgebraInvolution.changeCoefficients (finiteCompletionMap v))

omit [IsTotallyReal E] [IsScalarTower ℚ E A] [Module.Finite ℚ A] in
private theorem finiteCompletionTensorMap_tmul (v : FinitePlace E)
    (r : FiniteCompletion ℚ (below v)) (a : A) :
    finiteCompletionTensorMap v (r ⊗ₜ[ℚ] a) =
      finiteCompletionMap v r ⊗ₜ[E] a := rfl

omit [IsTotallyReal E] [Module.Finite ℚ A] in
private theorem evalTensor_finiteAdelicScalarEquiv (v : FinitePlace E) (x : Af ⊗[ℚ] A) :
    evalTensor v (finiteAdelicScalarEquiv (E := E) x) =
      finiteCompletionTensorMap v (AlgebraInvolution.changeCoefficients (finiteEvaluation (below v)) x) :=
  by
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      change evalTensor v ((finiteAdeleTensorEquiv ℚ E (r ⊗ₜ[ℚ] (1 : E))) ⊗ₜ[E] a) =
        finiteCompletionTensorMap v (AlgebraInvolution.changeCoefficients (finiteEvaluation (below v))
          (r ⊗ₜ[ℚ] a))
      rw [changeCoefficients_tmul, finiteCompletionTensorMap_tmul]
      change finiteAdeleTensorEquiv ℚ E (r ⊗ₜ[ℚ] (1 : E)) v ⊗ₜ[E] a =
        finiteCompletionMap v (r (below v)) ⊗ₜ[E] a
      rw [finiteAdeleTensorEquiv_tmul_apply, _root_.map_one, mul_one]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- Evaluation at a finite place of the totally real field factors through the
finite completion at the rational prime below it. -/
theorem finiteCompletionUnit_finiteLocalMap (v : FinitePlace E) (y : (s).FiniteAdelicPoints) :
    pUnit v y = Units.map (finiteCompletionTensorMap v).toMonoidHom
      (((s).baseChange (FiniteCompletion ℚ (below v))).underlyingUnit
        ((s).finiteLocalMap (below v) y)) :=
  Units.ext (evalTensor_finiteAdelicScalarEquiv v _)

omit [IsScalarTower ℚ F A] in
/-- Stable local components have the prescribed multipliers, and their units are
conjugate in the ambient local tensor algebras at every place. -/
theorem multiplier_eq_and_isConj_units_of_stableLocalComponents
    {γ : (s).similitudes} {x : (s).Points ℝ} {y : (s).FiniteAdelicPoints}
    (h : HasStableLocalComponents D γ x y) :
    Points.multiplier s ℝ (atReal γ) = Points.multiplier s ℝ x ∧
      Points.multiplier s Af (atFinite γ) = Points.multiplier s Af y ∧
      (∀ v : InfinitePlace E, IsConj (extendUnit v.Completion (g γ)) (rUnit v x)) ∧
      ∀ v : FinitePlace E, IsConj (extendUnit (FiniteCompletion E v) (g γ)) (pUnit v y) := by
  have hR : IsConj ((s).pointsMap (IsScalarTower.toAlgHom ℚ ℝ ℂ) (atReal γ))
      ((s).pointsMap (IsScalarTower.toAlgHom ℚ ℝ ℂ) x) := h.1
  have hQ (p : FinitePlace ℚ) :
      IsConj ((s).pointsMap (IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ p)
        (AlgebraicClosure (FiniteCompletion ℚ p))) ((s).finiteLocalMap p (atFinite γ)))
        ((s).pointsMap (IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ p)
          (AlgebraicClosure (FiniteCompletion ℚ p))) ((s).finiteLocalMap p y)) := by
    rw [finiteLocalMap_diagonal, pointsMap_diagonalPoints]
    exact h.2 p
  refine ⟨multiplier_eq_of_isConj_pointsMap s hR, ?_, ?_, ?_⟩
  · apply Units.ext
    apply RestrictedProduct.ext
    intro p
    exact congrArg Units.val (multiplier_eq_of_isConj_pointsMap s (hQ p))
  · intro v
    rw [← D.realCompletionUnit_diagonal]
    exact (D.realCompletionUnit v).map_isConj (underlyingUnit_isConj_of_isConj_pointsMap s hR)
  · intro v
    have hc := (Units.map (finiteCompletionTensorMap (A := A) v).toMonoidHom).map_isConj
      (underlyingUnit_isConj_of_isConj_pointsMap s (hQ (below v)))
    rw [← D.finiteCompletionUnit_finiteLocalMap, ← D.finiteCompletionUnit_finiteLocalMap] at hc
    change IsConj (finiteCompletionUnit v (extendUnit Af (g γ))) (pUnit v y) at hc
    simpa only [finiteCompletionUnit_extendUnit] using hc

end CentralSimpleUnitaryData

end Langlands.Shimura
