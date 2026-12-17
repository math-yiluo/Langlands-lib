import Langlands.Endoscopy.GLTwist
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Group.GL.ReverseBlocks

/-! # Pinned pullback of GL inducing data and sections -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining

universe u v z

/-- The norm exponents after the pinned conjugate inverse transpose. -/
def thetaParameter {r : ℕ} (s : Fin r → ℂ) (i : Fin r) : ℂ := -s i.rev

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} (B : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData B)

/-- On the reversed Levi each representation is pulled back by the pinned twist
of that block. The exponent is kept separate. -/
def thetaBlocks : Blocks.{u,v} F.canonicalTopologicalData B.reverse :=
  letI := F.canonicalTopologicalData.topology
  letI := NormalizedIntertwining.isTopologicalRing F.canonicalTopologicalData
  fun i => SmoothRep.pullback (glTwistContinuous c (B.size i.rev) hc hcont) (π i.rev)

/-- Relabel the values of sections, retaining the vector in each original factor. -/
def thetaTensor : BlockTensor F.canonicalTopologicalData B π ≃ₗ[ℂ]
    BlockTensor F.canonicalTopologicalData B.reverse (thetaBlocks F c hc hcont B π) :=
  PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) Fin.revPerm

/-- The pullback on a normalized induction, specified pointwise on the full group. -/
structure PinnedPullback (s : Fin B.length → ℂ) where
  equiv :
    letI := F.canonicalTopologicalData.topology
    Representation.Equiv ((induced F.canonicalTopologicalData B π s).representation.comp
      (glTwist c n hc).toMonoidHom)
        (induced F.canonicalTopologicalData B.reverse (thetaBlocks F c hc hcont B π)
          (thetaParameter s)).representation
  eval : ∀ (f : induced F.canonicalTopologicalData B π s) (g : GeneralLinear n F.Carrier),
    inducedEval (equiv.toLinearEquiv f) g =
      thetaTensor F c hc hcont B π (inducedEval f (glTwist c n hc g))

end

/-- On all smooth inducing data the pinned pullback of normalized sections exists
and is unique. -/
def PinnedPullbackStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} (B : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData B)
    (s : Fin B.length → ℂ),
    Nonempty (PinnedPullback F c hc hcont B π s) ∧
      Subsingleton (PinnedPullback F c hc hcont B π s)

end Langlands.Endoscopy.TwistedGL
