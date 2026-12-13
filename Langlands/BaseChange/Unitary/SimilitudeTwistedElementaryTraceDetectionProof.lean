import Langlands.BaseChange.Unitary.SimilitudeElementaryTraceDetectionReduction
import Langlands.BaseChange.Unitary.SimilitudeIwahoriPrincipalSeriesProof

/-!
# Detection of unramified principal series by the twisted elementary trace

The proof applies the Borel–Casselman theorem for the upper similitude group to the
Iwahori-fixed vectors obtained from the elementary trace formula and Jacquet’s lemma.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Jacquet
open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary

/-- **Detection of unramified principal series by the twisted elementary trace** (Labesse
1990, Prop. 5, twisted form). -/
theorem unramifiedSimilitudeTwistedElementaryTraceDetection {F : Type*} [Field F]
    [CharZero F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {n : ℕ} [NeZero n] {D : UnramifiedSimilitudeDatum F n} (p : SimilitudeElementaryParameter D)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (KL JL : CompactOpenLevel D.upper.G)
    (ρ : Representation ℂ D.upper.G V) (hρ : IsAdmissible ρ)
    (A : ρ.Equiv (ρ.comp D.action.toMonoidHom)) :
    UnramifiedSimilitudeTwistedElementaryTraceDetection p KL JL ρ hρ A :=
  unramifiedSimilitudeTwistedElementaryTraceDetection_of_iwahoriPrincipalSeries p KL JL ρ hρ A
    (similitudeIwahoriPrincipalSeries D.upper ρ hρ)

end Langlands.BaseChange.Unitary
