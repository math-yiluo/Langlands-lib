import Langlands.BaseChange.Unitary.SimilitudeElementaryTraceDetectionReduction
import Langlands.BaseChange.Unitary.SimilitudeIwahoriPrincipalSeriesProof

/-!
# Detection of unramified principal series by the elementary trace

The proof applies the Borel–Casselman theorem for the base similitude group to the
Iwahori-fixed vectors obtained from the elementary trace formula and Jacquet’s lemma.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Jacquet
open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary

/-- **Detection of unramified principal series by the elementary trace** (Labesse 1990,
Prop. 5). -/
theorem unramifiedSimilitudeElementaryTraceDetection {F : Type*} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    {D : UnramifiedSimilitudeDatum F n} (p : SimilitudeElementaryParameter D)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (KF JF : CompactOpenLevel D.base.G)
    (ρ : Representation ℂ D.base.G V) (hρ : IsAdmissible ρ) :
    UnramifiedSimilitudeElementaryTraceDetection p KF JF ρ hρ :=
  unramifiedSimilitudeElementaryTraceDetection_of_iwahoriPrincipalSeries p KF JF ρ hρ
    (similitudeIwahoriPrincipalSeries D.base ρ hρ)

end Langlands.BaseChange.Unitary
