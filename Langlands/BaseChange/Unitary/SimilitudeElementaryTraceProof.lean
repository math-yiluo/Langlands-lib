import Langlands.BaseChange.Unitary.SimilitudeElementaryTrace
import Langlands.BaseChange.Unitary.SimilitudeLocalTopology
import Langlands.Representation.Jacquet.ElementaryTraceProof
import Langlands.BaseChange.Unitary.SimilitudeRadicalModulus

/-!
# The elementary trace for unramified unitary similitude groups

The ordinary elementary trace of Labesse's Proposition 4 for the similitude group of an
unramified unitary datum: the general elementary trace `Langlands.Jacquet.elementaryTraceStatement`
at the standard radical and Levi of the parameter, with the density identified with
`rootDensity` by `SimilitudeModel.elementaryTraceDensity_centralLevi`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Jacquet
open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- **Elementary trace for an unramified unitary similitude group** [Labesse 1990, Prop. 4].
The binders are written out in the order of the statement's section variables, so that the
theorem's universe parameters correspond to the statement's. -/
theorem unramifiedSimilitudeElementaryTrace {F : Type*} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    {D : UnramifiedSimilitudeDatum F n} (p : SimilitudeElementaryParameter D)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (KF JF : CompactOpenLevel D.base.G)
    (ρ : Representation ℂ D.base.G V) (hρ : IsAdmissible ρ) :
    UnramifiedSimilitudeElementaryTrace p KF JF ρ hρ := by
  intro hlev hopen
  have hdens := D.base.elementaryTraceDensity_centralLevi p.base
  obtain ⟨hfin, h⟩ := elementaryTraceStatement D.base.normalizedHaar ρ hρ KF JF
    (D.base.standardRadical p.base.shape) p.leviF (D.base.standardOppositeRadical p.base.shape)
    (D.base.isClosed_standardRadical p.base.shape) (D.base.isClosed_standardLevi p.base.shape)
    (D.base.standardLevi_le_normalizer p.base.shape) p.base.centralLevi hlev hopen
  refine ⟨hfin, hdens, ?_⟩
  rw [← hdens]
  exact h

end Langlands.BaseChange.Unitary
