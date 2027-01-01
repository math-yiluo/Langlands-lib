import Langlands.Ngo.Ordinary

/-! # Root conditions for the given Kostant evaluation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open ToralTwist Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y
attribute [local instance] PinnedOrbit.affine

/-- Normalization of the Kostant orbit evaluation implies the root condition
on all tests and the regular torus comparison in the same coordinates. -/
def KostantCameralRootStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum.{i,u,y}} {k : Type u} [Field k] [Algebra k ↥𝒪[F]]
    {ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
    {A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ (basedAutomorphisms D.datum D.base).subtype}
    {W : A.Weyl} {c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ A.base.bundle}
    {J : CameralTorus W c} {s : ReductiveLieOrbit J.group}
    {P : PinnedOrbit (A := D) A (J := J) s} (K : KostantOrbit P),
    GoodCharacteristic k D.base → K.evaluation.IsRoot ∧ K.evaluation.Regular

end Langlands.Ngo
