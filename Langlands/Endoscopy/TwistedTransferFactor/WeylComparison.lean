import Langlands.Endoscopy.TwistedTransferFactor.WeylIntermediary
import Langlands.Endoscopy.TwistedTransferFactor.DualChart

/-! # Comparing normalizer lifts in the two dual groups -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer Parameter Generic Data TransferFactor
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace DualChart

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {N : NormChart α θ}
  {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : EndoscopicDatum L a} (C : DualChart N D)
  {Γ : Type u} [Group Γ] (q : W →* Γ)

/-- Actions on the two torus lattices, their Galois–Weyl lifts and the centralizer
condition for the small torus in the ambient dual group. -/
structure WeylActions where
  ambient : Representation ℤ Γ (cocharacterLattice N.P.torus)
  endoscopic : Representation ℤ Γ (cocharacterLattice N.Q.torus)
  equivariant : ∀ σ y, ambient σ y ≫ N.ξ = endoscopic σ (y ≫ N.ξ)
  centralizer : ∀ d ∈ L.dual, (∀ t, Commute d (C.jG (pullDual N.ξ t))) → d ∈ C.jG.range
  liftsG : ∃ x s, IsDualSplitting L.group N.P.rootDatum N.P.base C.jG x s ∧
    ∀ w, ∃ ω m, IsGaloisWeylTwist L.group N.P.rootDatum N.P.base ambient q C.jG x s w ω m ∧
      Commute (m * s w) L.twist
  liftsH : ∃ x s, IsDualSplitting D.group N.Q.rootDatum N.Q.base C.jH x s ∧
    ∀ w, ∃ ω m, IsGaloisWeylTwist D.group N.Q.rootDatum N.Q.base endoscopic q C.jH x s w ω m

/-- Lifts in the intermediary in matrix coordinates over a specified element. -/
def WeylActions.IsLift {C : DualChart N D} {q : W →* Γ} (R : C.WeylActions q)
    (w : W) (d : ComplexGL L.n) : Prop :=
  (d,w) ∈ D.group ∧ ∀ t, d * C.jH t * d⁻¹ = C.jH (dualAct q R.endoscopic w t)

end DualChart

/-- Every endoscopic lift realizes the ambient action after alignment, with a
unique torus factor relative to a common lift commuting with the twist. -/
def WeylComparisonStatement : Prop :=
  ∀ {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {N : NormChart α θ}
    {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : EndoscopicDatum L a} (C : DualChart N D)
    {Γ : Type u} [Group Γ] (q : W →* Γ) (R : C.WeylActions q) (w : W),
    (∃ d, R.IsLift w d) ∧
    ∃ b : ComplexGL L.n, (b,w) ∈ L.group ∧ Commute b L.twist ∧
      (∀ t, b * C.jG t * b⁻¹ = C.jG (dualAct q R.ambient w t)) ∧
      ∀ d, R.IsLift w d → let u := C.g * d * C.g⁻¹
        (∃! v, u = C.jG v * b) ∧ ∀ t, u * C.jG t * u⁻¹ = C.jG (dualAct q R.ambient w t)

end Langlands.Endoscopy.TwistedTransferFactor
