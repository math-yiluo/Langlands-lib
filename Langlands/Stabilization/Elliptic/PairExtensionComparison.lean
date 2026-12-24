import Langlands.Stabilization.Elliptic.PairCocycle
import Langlands.Stabilization.Elliptic.GaloisDatum

/-! # Comparing two extensions over the same ambient dual torus -/

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false

/-- After conjugation by `x`, the datum has parameter `u` in the indicated
ambient dual torus, contains this torus and realizes its Galois action by
individual lifts. -/
def PairLift.RealizesParameter {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (a : Choice F G)
    (D : ExtensionDatum L) (x : ComplexGL L.n) (u : TorusDualPoints a) : Prop :=
  x ∈ L.dual ∧ x * D.s * x⁻¹ = M.embed a u ∧
  (∀ z, x⁻¹ * M.embed a z * x ∈ D.dual) ∧
  ∀ σ : Gal(AlgebraicClosure F/F), ∃ g : ComplexGL L.n, (x⁻¹ * g * x, σ) ∈ D.group ∧
    ∀ z, g * M.embed a z * g⁻¹ = M.embed a (PairLift.act a σ z)

/-- The two conjugators give an equivalence of extensions when the torus
parameters have equal restriction to the simply connected torus. -/
def PairExtensionComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L),
    IsConnectedReductive G → ∀ (a : Choice F G) (D E : ExtensionDatum L)
      (x y : ComplexGL L.n) (u v : TorusDualPoints a),
    PairLift.RealizesParameter M a D x u → PairLift.RealizesParameter M a E y v →
    toScDual a u = toScDual a v → D.IsEquivalence E (y⁻¹ * x)

end Langlands.Stabilization.Elliptic
