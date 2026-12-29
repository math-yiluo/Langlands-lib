import Langlands.Endoscopy.CoTempered.MixedNestedExchange

/-! # The ordered two-block coefficient of a segment head -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open AllFieldBZ AllFieldBZ.LocalFieldPackage.TopologicalData GeneralLinear MixedTwoStages
open Induction.BinaryTensor
open scoped TensorProduct
namespace MixedLinearCut
variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData)

/-- The upper Jacquet module of a head reads the high part first. -/
def cuts (Δ : Segment.{0,0} T) (q : ℕ) (hq : 0 < q) (hl : q < Δ.length) : Fin 2 → Segment.{0,0} T :=
  ![Δ.terminal q hl, Δ.initial q hq]

theorem sum (Δ : Segment.{0,0} T) (q : ℕ) (hq : 0 < q) (hl : q < Δ.length) :
    ∑ i, (cuts T Δ q hq hl i).degree = Δ.degree := by
  rw [Fin.sum_univ_two, Nat.add_comm]
  exact Δ.initial_degree_add_terminal_degree q hq hl

/-- A surjective linear coefficient on the actual parabolic with positive half character. -/
def Coefficient {E : Type} [Field E] [TopologicalSpace E] {n m l : ℕ} (D : Block E n m l)
    (π : SmoothRep.{0,0,0} ℂ (GeneralLinear l E)) (X : SmoothRep.{0,0,0} ℂ (GeneralLinear n E))
    (Y : SmoothRep.{0,0,0} ℂ (GeneralLinear m E)) : Prop :=
  ∃ f : π →ₗ[ℂ] X ⊗[ℂ] Y, f ≠ 0 ∧ Function.Surjective f ∧
    ∀ (z : D.J) v, f (π.representation z.val v) =
      ((D.half z : ℂˣ) : ℂ) • external X.representation Y.representation (D.coord z) (f v)
end MixedLinearCut
open MixedLinearCut

/-- Split any head at a proper cut. Taking `q` one below the length gives
the positive endpoint and the remaining negative segment. -/
def MixedLinearCutStatement : Prop :=
  ∀ (F : LocalFieldPackage.{0}) (T : F.TopologicalData),
    letI := T.topology
    ∀ (Δ : Segment.{0,0} T) (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F.Carrier)),
      T.IsSegmentHead Δ π → ∀ (q : ℕ) (hq : 0 < q) (hl : q < Δ.length),
      ∃ (X : SmoothRep.{0,0,0} ℂ (GeneralLinear (Δ.terminal q hl).degree F.Carrier))
        (Y : SmoothRep.{0,0,0} ℂ (GeneralLinear (Δ.initial q hq).degree F.Carrier)),
        T.IsSegmentHead (Δ.terminal q hl) X ∧ T.IsSegmentHead (Δ.initial q hq) Y ∧
        Coefficient (MixedNestedExchange.block T (cuts T Δ q hq hl) (sum T Δ q hq hl)) π X Y

#check MixedLinearCutStatement
end Langlands.Endoscopy.CoTempered
