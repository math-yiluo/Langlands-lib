import Langlands.Endoscopy.MW.EllipticExtension

/-! # The reverse centralizer construction for an endoscopic Levi -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u
variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n}

/-- The identity component of the fixed center in matrix coordinates. -/
def fixedCenterComponent {n : ℕ} (C : Subgroup (ComplexGL n × W)) : Set (ComplexGL n) :=
  connectedComponentIn {g | (g, (1 : W)) ∈ C ∧ ∀ x ∈ C, x.1 * g = g * x.1} 1

/-- A Levi in the endoscopic L-group, given by its split extension and
its connected dual, the centralizer of its connected fixed center. -/
structure DatumLevi (E : EndoscopicDatum L a) where
  group : Subgroup (ComplexGL L.n × W)
  le : group ≤ E.group
  split : ∃ c : W →* ComplexGL L.n × W, Continuous c ∧ ∀ w, c w ∈ group ∧ (c w).2 = w
  connected : IsConnected {g | (g, (1 : W)) ∈ group}
  dual : ∀ g : ComplexGL L.n, (g, (1 : W)) ∈ group ↔
    g ∈ E.dual ∧ g ∈ Subgroup.centralizer (fixedCenterComponent group)

/-- Conditions for using the parameter as the representative of the twist. -/
structure ParameterTwist (E : EndoscopicDatum L a) : Prop where
  stable : ∀ x ∈ L.group, (E.s, (1 : W)) * x * (E.s, (1 : W))⁻¹ ∈ L.group
  stable_inv : ∀ x ∈ L.group, (E.s, (1 : W))⁻¹ * x * (E.s, (1 : W)) ∈ L.group

variable {E : EndoscopicDatum L a}

abbrev ParameterTwist.model (B : ParameterTwist E) : TwistedMatrixLGroup W where
  toMatrixLGroup := L.toMatrixLGroup
  twist := E.s
  twist_conj := B.stable
  twist_conj_inv := B.stable_inv

namespace DatumLevi
variable (C : DatumLevi E)

/-- The commutant in the ambient L-group. -/
def reverseGroup : Subgroup (ComplexGL L.n × W) :=
  L.group ⊓ (Subgroup.centralizer (fixedCenterComponent C.group)).comap
    (MonoidHom.fst _ _)

/-- The commutant in the twisted L-space. -/
def reverseSpace : Set (ComplexGL L.n × W) :=
  {x | (x.1 * L.twist⁻¹, x.2) ∈ L.group ∧
    x.1 ∈ Subgroup.centralizer (fixedCenterComponent C.group)}

end DatumLevi

/-- MW I.3.4 in matrix coordinates, including reconstruction when the
ambient dual centralizer is connected. -/
def ReverseLeviStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (E : EndoscopicDatum L a),
    ∃ B : ParameterTwist E, ∀ C : DatumLevi E,
      E.group ⊓ C.reverseGroup = C.group ∧
      (∀ w : W, ∃ x ∈ C.reverseGroup, x.2 = w) ∧
      (E.s, (1 : W)) ∈ C.reverseSpace ∧
      (∀ x, x ∈ C.reverseSpace ↔ x * (E.s, (1 : W))⁻¹ ∈ C.reverseGroup) ∧
      (E.group : Set _) = dualProduct L E.s C.group ∧
      (IsConnected {g | (g, (1 : W)) ∈ C.reverseGroup} →
        ∃ M : DualSubgroup B.model, M.group = C.reverseGroup ∧ M.IsJointLevi ∧
          connectedComponentIn (M.jointCenter : Set (ComplexGL L.n)) 1 =
            fixedCenterComponent C.group ∧
          ∃ D : EndoscopicDatum M.model a,
            D.group = C.group ∧ D.s = E.s ∧ D.cocycle = E.cocycle ∧ D.IsElliptic)

end Langlands.Endoscopy.MW
