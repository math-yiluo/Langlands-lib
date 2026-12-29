import Langlands.Endoscopy.Generic.RootProductDescent

/-! # Phases of root products with opposite characters -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open SimultaneousTransfer
universe u

/-- The characters of the terms come from the charts, without any
smallness condition on the norms. -/
def RootCoordinates.Compatible {F : Type u} [Field F] {R : RootProduct F}
    (M : RootCoordinates R) : Prop :=
  ∀ j, let r := R.term j
       ∃ i : r.K →ₐ[F] (M.chart j).K, ∀ v : r.Kˣ,
         r.χ v = (M.chart j).χ (Units.map i.toMonoidHom v)

/-- An opposite character on a proper ultrametric chart field has finite
image. Both the original and leading products of compatible terms are phases. -/
def RootProductPhaseStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F],
    (∀ C : RootChart F, ProperSpace C.K → (Set.range C.χ).Finite ∧
      ∃ n : ℕ, 0 < n ∧ ∀ x, C.χ x ^ n = 1 ∧ ‖(C.χ x : ℂ)‖ = 1) ∧
    ∀ (R : RootProduct F) (M : RootCoordinates R), (∀ j, ProperSpace (M.chart j).K) →
      (M.Compatible → ‖(R.deltaII : ℂ)‖ = 1) ∧
      ∀ h : M.Regular, ‖(M.product h : ℂ)‖ = 1

end Langlands.Endoscopy.Generic
