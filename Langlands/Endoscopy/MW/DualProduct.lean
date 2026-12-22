import Langlands.Endoscopy.Data.Out
import Langlands.Endoscopy.TwistedTransferFactor.Datum

/-! # The connected centralizer product on the dual side -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u
variable {W : Type u} [Group W]

/-- A twisted L-subgroup in the same matrix coordinates, with the same
representative for the twist. This includes standard twisted Levi subgroups. -/
structure DualSubgroup (L : TwistedMatrixLGroup W) where
  group : Subgroup (ComplexGL L.n × W)
  le : group ≤ L.group
  connected : IsConnected {g | (g, (1 : W)) ∈ group}
  stable : ∀ x ∈ group, (L.twist, (1 : W)) * x * (L.twist, (1 : W))⁻¹ ∈ group
  stable_inv : ∀ x ∈ group, (L.twist, (1 : W))⁻¹ * x * (L.twist, (1 : W)) ∈ group

variable {L : TwistedMatrixLGroup W}

abbrev DualSubgroup.model (M : DualSubgroup L) : TwistedMatrixLGroup W where
  n := L.n
  group := M.group
  connected := M.connected
  twist := L.twist
  twist_conj := M.stable
  twist_conj_inv := M.stable_inv

/-- The Weil-fixed center in the common coordinates. -/
def DualSubgroup.fixedCenter (M : DualSubgroup L) : Subgroup (ComplexGL L.n) :=
  center M.model.toMatrixLGroup ⊓
    Subgroup.centralizer (Prod.fst '' (M.group : Set (ComplexGL L.n × W)))

/-- The set product of the identity component of the dual centralizer with
the subgroup of the smaller datum. -/
def dualProduct (L : TwistedMatrixLGroup W) (s : ComplexGL L.n)
    (C : Subgroup (ComplexGL L.n × W)) : Set (ComplexGL L.n × W) :=
  {x | ∃ g ∈ connectedComponentIn {y | y ∈ L.dual ∧ s * y = y * s} 1,
    ∃ m ∈ C, x = (g, (1 : W)) * m}

/-- Normalize the smaller datum by a central translate, then extend for
every parameter in the Weil-fixed central coset. -/
def DualProductStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (M : DualSubgroup L), M.model.toMatrixLGroup.IsReductiveModel →
    (∃ n : ℕ, 0 < n ∧ L.twist ^ n ∈ M.model.dual) →
    ∀ (a : W → ComplexGL L.n), IsCocycle L.toMatrixLGroup a →
    ∀ D : EndoscopicDatum M.model a,
      ∃ z ∈ center M.model.toMatrixLGroup, ∀ v ∈ M.fixedCenter,
        ∃ E : EndoscopicDatum L a,
          E.s = v * z * D.s ∧ E.cocycle = a ∧
          (E.group : Set _) = dualProduct L E.s D.group ∧
          D.group ≤ E.group ∧ D.dual ≤ E.dual ∧
          (D.dual : Set _) = connectedComponentIn
            {g | g ∈ M.model.dual ∧ g ∈ E.dual} 1 ∧
          TwistedTransferFactor.IsDatumImage L a E.group (E.s * L.twist⁻¹)

end Langlands.Endoscopy.MW
