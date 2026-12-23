import Langlands.Stabilization.Elliptic.PairCocycle

/-! # The Galois extension attached to an elliptic torus and a lift -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PairLift

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The matrix conditions on the extension in the existence construction of
Kottwitz's Lemma 9.7. In particular, the lifts acting on the given torus are
required individually over each Galois element. -/
def IsExtension (M : DualModel F G L) (a : Choice F G) (u : TorusDualPoints a)
    (E : Subgroup (ComplexGL L.n × Γ)) : Prop :=
  let s := M.embed a u
  let H := E.comap (MonoidHom.inl (ComplexGL L.n) Γ)
  E ≤ L.group ∧ IsClosed (E : Set (ComplexGL L.n × Γ)) ∧
  Module.End.IsSemisimple (Matrix.toLin' s.val) ∧
  (H : Set (ComplexGL L.n)) = connectedComponentIn {g | g ∈ L.dual ∧ s * g = g * s} 1 ∧
  (M.embed a).range ≤ H ∧
  (∀ σ : Γ, ∃ g : ComplexGL L.n, (g, σ) ∈ E ∧
    ∀ z, g * M.embed a z * g⁻¹ = M.embed a (act a σ z)) ∧
  (∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ ∀ σ ∈ U, (1, σ) ∈ E) ∧
  (∀ x ∈ E, (s, (1 : Γ)) * x * (s, (1 : Γ))⁻¹ = (cocycle M a u x.2, (1 : Γ)) * x) ∧
  connectedComponentIn {h | h ∈ H ∧ ∀ x ∈ E,
      MonoidHom.inl (ComplexGL L.n) Γ h * x = x * MonoidHom.inl (ComplexGL L.n) Γ h} 1 ⊆
    (Endoscopy.Data.center L : Set (ComplexGL L.n))

end PairLift

/-- From an elliptic torus and a point giving a central cocycle, construct a
closed extension with kernel the connected centralizer and with elliptic fixed centre. -/
def PairExtensionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (a : Choice F G),
    IsEllipticTorus a →
    (∀ v : TorusDualPoints a, toScDual a v = 1 → M.embed a v ∈ Endoscopy.Data.center L) →
    ∀ u : TorusDualPoints a, IsCocycle L (PairLift.cocycle M a u) →
      ∃ E : Subgroup (ComplexGL L.n × Gal(AlgebraicClosure F/F)), PairLift.IsExtension M a u E

end Langlands.Stabilization.Elliptic
