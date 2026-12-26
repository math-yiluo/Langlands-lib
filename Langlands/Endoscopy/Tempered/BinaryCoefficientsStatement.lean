import Langlands.Endoscopy.Tempered.BinaryExteriorStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Outer HarmonicAnalysis MeasureTheory

universe u v w i g r o a

/-- Unit masses at the zero Lie element and total mass of a lift to the
trivial group, for the Haar measure fixed in the packet table. -/
def ZeroFactorNormalization {F : Type g} [NontriviallyNormedField F]
    (H : LocalGroup.{g}) {Q : Type g}
    (T : Chart (BC .sp 0 F) (SchwartzBruhat H.X) Q) (N : Nilpotents (BC .sp 0 F)) : Prop :=
  (∀ f, T.fourier f 0 = f 0) ∧ (∀ f, N.regular f = f 0) ∧
  ∀ f, (∫ h, T.lift f h ∂H.haar) = f 0

set_option maxHeartbeats 1400000 in
/-- Compute both ordinary coefficients for the rank-zero targets of the
exterior transfer on an orthogonal plane. -/
def BinaryCoefficientsStatement : Prop :=
  ∀ {F : Type g} [NontriviallyNormedField F]
    {W : Type u} [Group W] [TopologicalSpace W]
    (B : PacketTable.{u,v,w,i,g,r,o} (none : Option (Quadratic W)))
    (x : Key (none : Option (Quadratic W))) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (s : A (B.P x).I) {d : Fˣ} (M : Realization B x D s 0 0 d)
    (P : M.Descent) (ψ : AddChar F ℂ),
    Nonempty (D.E x s).posPacket.Occ → (D.E x s).posPacket.MultiplicityFree →
    Nonempty (D.E x s).negPacket.Occ → (D.E x s).negPacket.MultiplicityFree →
    P.E.jacobian = 1 → P.G.jacobian = 1 →
    ZeroFactorNormalization (positiveGroup B x D s) P.E P.B.nil →
    ZeroFactorNormalization (negativeGroup B x D s) P.G P.C.nil →
    OrdinaryCoefficients (B := B) (x := x) (D := D) (s := s) P ψ

end Langlands.Endoscopy.Tempered
