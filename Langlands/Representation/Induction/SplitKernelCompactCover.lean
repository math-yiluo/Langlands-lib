import Langlands.Representation.Induction.SplitKernelEquivariant
import Langlands.Analysis.Local.CompactOpenCoverUnimodularityProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Topology.CompactOpen.NeighborhoodBasis

/-!
# The split-kernel integral equivalence for a kernel covered by compact open subgroups

`splitKernelCompactEquivariantEquiv` takes Haar measures on the kernel `N = r.ker` and on the
intersection `I = H ∩ N`, both right invariant, and a compatible quotient measure on `I \ N`.
When `G` is locally compact, Hausdorff and nonarchimedean, and every element of `N` lies in a
compact open subgroup of `N`, all these measures exist: both Haar measures are right invariant
by `Haar.compactOpenCoverUnimodularity`, and a compatible quotient measure exists by
`QuotientIntegration.compatibleMeasureExists`. This module chooses them and records the
resulting equivariant equivalence, whose source and target do not depend on the choices.
-/

noncomputable section

namespace Langlands.Induction

open MeasureTheory MeasureTheory.Measure
open QuotientIntegration

universe uG uL uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [T2Space G] [NonarchimedeanGroup G]
  {L : Type uL} [Group L] [TopologicalSpace L]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (r : G →* L) (s : L →* G) (H : Subgroup G) (hsH : ∀ l, s l ∈ H)
  (hrs : ∀ l, r (s l) = l) (hr : Continuous r) (hs : Continuous s) (hH : IsClosed (H : Set G))
  [LocallyCompactSpace r.ker] [MeasurableSpace r.ker] [BorelSpace r.ker]
  [MeasurableSpace (H.comap r.ker.subtype)] [BorelSpace (H.comap r.ker.subtype)]
  (hcover : ∀ x : r.ker, ∃ K : OpenSubgroup r.ker, IsCompact (K : Set r.ker) ∧ x ∈ K)

/-- The split-kernel quotient integral as an equivariant equivalence, with Haar measures and a
compatible quotient measure chosen from the compact open cover of the kernel. -/
def splitKernelCompactCoverEquiv (σ : Representation ℂ H V) (hσ : IsSmooth σ) :
    Representation.Equiv (((compactInduced H σ).toCoinvariants r.ker).comp s)
      (twist (Jacquet.complexCharacter (splitKernelHaarRatio r s H hsH hH))
        (splitKernelCoefficientAction r s H hsH σ)) := by
  let I := H.comap r.ker.subtype
  have hI : IsClosed (I : Set r.ker) := isClosed_splitKernelIntersection r H hH
  let : LocallyCompactSpace I := hI.locallyCompactSpace
  let : MeasurableSpace (LeftQuotient I) := borel _
  have : BorelSpace (LeftQuotient I) := ⟨rfl⟩
  let μN : Measure r.ker := haar
  let μI : Measure I := haar
  have : IsMulRightInvariant μN := (Haar.compactOpenCoverUnimodularity hcover).1 μN
  have : IsMulRightInvariant μI := (Haar.compactOpenCoverUnimodularity hcover).2 I hI μI
  have hex := compatibleMeasureExists I hI μN μI
  let ν := Classical.choose hex
  have hν : IsCompatible I μN μI ν := Classical.choose_spec hex
  have : ν.Regular := hν.regular
  have hBasis : ∀ O : Set r.ker, IsOpen O → (1 : r.ker) ∈ O →
      ∃ K : OpenSubgroup r.ker, IsCompact (K : Set r.ker) ∧ (K : Set r.ker) ⊆ O :=
    fun O hO h1 => compactOpenSubgroupBasis r.ker O (hO.mem_nhds h1)
  exact splitKernelCompactEquivariantEquiv r s H hsH hrs hr hs hH σ hσ ν hBasis μN μI hν

end Langlands.Induction
