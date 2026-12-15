import Langlands.Endoscopy.Parameter.WeilDuality
import Langlands.Endoscopy.Parameter.Diagonal
import Langlands.Endoscopy.Parameter.WeilDelignePair
import Mathlib.Data.Finsupp.Multiset

/-! # Jordan–Hölder factors of the infinitesimal Weil parameter -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation LocalKind
open scoped Classical
universe u v
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- The Jordan–Hölder multiset of a continuous finite-dimensional representation. -/
def weilConstituents (A : ContinuousObjects.{u,v} W) : Multiset (IrreducibleBasis.{u,v} W) :=
  Finsupp.toMultiset ((coefficients A).mapRange Int.toNat rfl)

theorem weilConstituents_count (A : ContinuousObjects.{u,v} W) (b : IrreducibleBasis.{u,v} W) :
    ((weilConstituents A).count b : ℤ) = coefficients A b := by
  rw [weilConstituents, Finsupp.count_toMultiset, Finsupp.mapRange_apply,
    coefficients, seriesSum_apply, Int.toNat_natCast]

theorem weilConstituents_equiv {A B : ContinuousObjects.{u,v} W}
    (e : FiniteRepresentation.Equiv A.val B.val) : weilConstituents A = weilConstituents B := by
  unfold weilConstituents
  rw [coefficients_eq_of_equiv e]

variable {n : ℕ} (ρ : W →* ComplexGL n)

/-- The matrix representation in its given coordinates. -/
def matrixObject : FiniteRepresentation.{0,u,0} ℂ W :=
  FiniteRepresentation.of (Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp ρ))

/-- Total extension to matrix homomorphisms for evaluating statistics on infinitesimal parameters. -/
def matrixConstituents : Multiset (IrreducibleBasis.{u,0} W) :=
  if h : (matrixObject ρ).IsContinuous then weilConstituents ⟨matrixObject ρ, h⟩ else 0

variable [IsTopologicalGroup W] (ν : WeilNorm W) (A : ARep nonarchimedean W n)

theorem diagonalWeil_continuous : (matrixObject (diagonalWeil A ν)).IsContinuous := by
  let V := Fin n → ℂ
  let := moduleTopology ℂ (Module.End ℂ V)
  let := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ V)
  let : IsModuleTopology ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (IsModuleTopology ℂ (Fin n → Fin n → ℂ))
  exact (IsModuleTopology.continuous_of_linearMap
    (Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)).toLinearMap).comp (wdWeil_continuous ν (diagonalL A))

theorem diagonalWeil_constituents : matrixConstituents (diagonalWeil A ν) =
    weilConstituents ⟨_,diagonalWeil_continuous ν A⟩ := dite_eq_left (diagonalWeil_continuous ν A)

theorem diagonalWeil_constituents_congr (B : ARep nonarchimedean W n) (g : ComplexGL n)
    (hg : ∀ t, g * A.val t = B.val t * g) :
    matrixConstituents (diagonalWeil A ν) = matrixConstituents (diagonalWeil B ν) := by
  rw [diagonalWeil_constituents, diagonalWeil_constituents]
  apply weilConstituents_equiv
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  refine Representation.Equiv.mk
    (LinearMap.GeneralLinearGroup.toLinearEquiv (Units.map e.toMonoidHom g)) ?_
  intro w
  change e g.val * e (diagonalWeil A ν w).val = e (diagonalWeil B ν w).val * e g.val
  rw [← map_mul, ← map_mul]
  exact congrArg e (congrArg Units.val (hg ((w, ν.diagonal w), ν.diagonal w)))

end Langlands.Endoscopy.Parameter
