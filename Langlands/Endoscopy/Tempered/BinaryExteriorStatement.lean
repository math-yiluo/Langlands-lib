import Langlands.Endoscopy.Tempered.ExteriorDetectionStatement
import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.Classification.LocalPacketTemperedness

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Outer HarmonicAnalysis

universe u v w i g r o a

set_option maxHeartbeats 1800000 in
/-- Twisted detection for the orthogonal plane with two rank-zero symplectic
factors. The expansion on the source is a consequence of the rank. -/
def BinaryExteriorStatement : Prop :=
  ∀ {F : Type g} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [IsUltrametricDist F] [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W]
    (B : PacketTable.{u,v,w,i,g,r,o} (none : Option (Quadratic W)))
    (x : Key (none : Option (Quadratic W))) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (s : A (B.P x).I) [MeasureTheory.Measure.IsMulRightInvariant (B.group x).haar]
    {d : Fˣ} (M : Realization B x D s 0 0 d) (O : M.OrbitalData)
    (P : M.Descent) (ψ : AddChar F ℂ) (ϖ : Fˣ),
    Normalized F → Continuous ψ → ψ ≠ 1 → ‖ϖ.val‖ < 1 →
    EvenIndex x.G 0 d → B.Paired x → x.G.Tempered x.ψ →
    (B.packet x).MultiplicityFree → B.EvenAction x → s ∉ (B.P x).family.plus →
    (B.group x).AbelianIndexTwo →
    RealizesMatching (B := B) (x := x) (D := D) (s := s) O →
    P.Geometric ϖ → P.SplitComparison O → P.LieTransfer ϖ → P.LocalLifts O ψ ϖ →
    OrdinaryCoefficients (B := B) (x := x) (D := D) (s := s) P ψ →
    (∀ (z : ℂ) (f : SchwartzBruhat (BC .oddSO 0 F)), P.D.lift (z • f) = z • P.D.lift f) →
    ∀ R : RodierSequence (B.group x) M.epsilon (BC .oddSO 0 F),
    R.Compatible P.D P.A.nil →
    IsOpen ((M.character ψ).ker : Set M.radical) →
    (∀ n, IsOpen ((R.η n).ker : Set (R.K n))) →
    Nonempty (RodierFiltration M.radical (M.character ψ) R.K R.η R.t) →
    ExteriorDatum B x D s M.epsilon M.radical (M.character ψ)

end Langlands.Endoscopy.Tempered
