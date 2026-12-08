import Langlands.Shimura.Unitary.HarrisCMTypePlaces
import Langlands.Shimura.Unitary.KottwitzChart
import Langlands.Global.AdelicFunctoriality.IntegralTopology
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# Matrix charts over the rational \(p\)-adic field and its valuation ring
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
  Langlands.Global.AdelicFunctoriality.IntegralTopology

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open Langlands.Global.AdelicFunctoriality

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]

local notation "v" => rationalPrimePlace p
local notation "L" w => adicCompletion K (Subtype.val w)
local notation "O" w => adicCompletionIntegers K (Subtype.val w)

scoped instance completedAlgebra (w : FinitePlacesAbove K v) : Algebra ℚ_[p] (L w) :=
  ((FiniteExtension.completionMap v w.1).comp
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).toRingEquiv.toRingHom).toAlgebra

scoped instance completedIntegersAlgebra (w : FinitePlacesAbove K v) : Algebra ℤ_[p] (O w) :=
  ((FiniteExtension.completionIntegersMap v w.1).comp
    (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).toRingEquiv.toRingHom).toAlgebra

scoped instance completedAlgebraOfIntegers (w : FinitePlacesAbove K v) : Algebra ℤ_[p] (L w) :=
  ((algebraMap (O w) (L w)).comp (algebraMap ℤ_[p] (O w))).toAlgebra

scoped instance completedIntegersScalarTower (w : FinitePlacesAbove K v) :
    IsScalarTower ℤ_[p] (O w) (L w) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance completedScalarTower (w : FinitePlacesAbove K v) :
    IsScalarTower ℤ_[p] ℚ_[p] (L w) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change FiniteExtension.completionMap v w.1
      (Subtype.val (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x)) =
    FiniteExtension.completionMap v w.1 (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x)
  exact congrArg (FiniteExtension.completionMap v w.1)
    (PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) ⟨p, Fact.out⟩ x)

scoped instance completedIntegersFinite (w : FinitePlacesAbove K v) :
    Module.Finite ℤ_[p] (O w) := by
  have h : (FiniteExtension.completionIntegersMap v w.1).Finite :=
    IntegralTopology.localFinite v w
  exact h.comp (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).toRingEquiv.finite

variable {A : Type*} [Ring A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A] {n : ℕ}

/-- The place-wise matrix charts as an algebra equivalence over `ℚ_[p]`. -/
def padicMatrixChart (φ : PlaceCharts K A v n) :
    (ℚ_[p] ⊗[ℚ] A) ≃ₐ[ℚ_[p]] MatrixProduct K v n where
  toRingEquiv :=
    (Algebra.TensorProduct.congr
      (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).toAlgEquiv
      (AlgEquiv.refl : A ≃ₐ[ℚ] A)).toRingEquiv.trans (chartEquiv φ)
  commutes' x := by
    funext w
    change φ w (PlaceTensor.placeTensorEquiv v A
      ((Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x) ⊗ₜ[ℚ] (1 : A)) w) =
      algebraMap ℚ_[p] (Matrix (Fin n) (Fin n) (L w)) x
    exact (congrArg (φ w) (PlaceTensor.placeTensorEquiv_tmul v A
      (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x) 1 w)).trans
      ((φ w).commutes (algebraMap ℚ_[p] (L w) x))

theorem padicMatrixChart_tmul (φ : PlaceCharts K A v n) (x : ℚ_[p]) (a : A)
    (w : FinitePlacesAbove K v) :
    padicMatrixChart φ (x ⊗ₜ[ℚ] a) w =
      φ w ((algebraMap ℚ_[p] (L w) x) ⊗ₜ[K] a) :=
  congrArg (φ w) (PlaceTensor.placeTensorEquiv_tmul v A
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x) a w)

variable (K p) in
/-- The inclusion of the product of integral matrix rings into the product over
the completed fields. -/
def integralMatrixInclusion (n : ℕ) :
    (∀ w : FinitePlacesAbove K v, Matrix (Fin n) (Fin n) (O w)) →ₐ[ℤ_[p]]
      MatrixProduct K v n where
  toRingHom := RingHom.pi fun w =>
    ((O w).toSubring.subtype.mapMatrix).comp (Pi.evalRingHom _ w)
  commutes' x := by
    funext w
    change (O w).toSubring.subtype.mapMatrix
        (algebraMap ℤ_[p] (Matrix (Fin n) (Fin n) (O w)) x) =
      algebraMap ℤ_[p] (Matrix (Fin n) (Fin n) (L w)) x
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
    rfl

variable (K p) in
/-- The product order over the completed valuation rings, as a `ℤ_[p]`-subalgebra. -/
def integralMatrixOrder (n : ℕ) : Subalgebra ℤ_[p] (MatrixProduct K v n) :=
  (integralMatrixInclusion p K n).range

theorem mem_integralMatrixOrder (X : MatrixProduct K v n) :
    X ∈ integralMatrixOrder p K n ↔ ∀ w i j, X w i j ∈ O w := by
  constructor
  · rintro ⟨Y, rfl⟩ w i j
    exact (Y w i j).property
  · intro h
    exact ⟨fun w i j => ⟨X w i j, h w i j⟩, rfl⟩

variable (K p) in
theorem integralMatrixOrder_fg (n : ℕ) : (integralMatrixOrder p K n).toSubmodule.FG := by
  classical
  let : ∀ w : FinitePlacesAbove K v, Module.Finite ℤ_[p] (Matrix (Fin n) (Fin n) (O w)) :=
    fun w => inferInstanceAs (Module.Finite ℤ_[p] (Fin n → Fin n → O w))
  exact Submodule.fg_range (integralMatrixInclusion p K n).toLinearMap

end Langlands.Shimura.KottwitzUnramified.PadicCharts
