import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.HarmonicAnalysis.Distribution.Subspace

/-! # Normalized parabolic character terms on an open subgroup of the packet group -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open MeasureTheory HarmonicAnalysis Aubert.General SimultaneousTransfer
universe g r

variable {L : LocalGroup.{g}}

/-- Parabolic data on the selected group, with its Haar measure restricted from `L`. -/
structure Cut (L : LocalGroup.{g}) (H : OpenSubgroup L.X) where
  [lc : LocallyCompactSpace H.toSubgroup]
  [na : NonarchimedeanGroup H.toSubgroup]
  [sc : SecondCountableTopology H.toSubgroup]
  P : Subgroup H.toSubgroup
  M : Subgroup H.toSubgroup
  U : Subgroup H.toSubgroup
  decomp : IsSemidirectDecomposition P M U
  closedU : IsClosed (U : Set H.toSubgroup)
  unimodular : IsUnimodularModulus U closedU
  closedM : IsClosed (M : Set H.toSubgroup)
  closedP : IsClosed (P : Set H.toSubgroup)
  proj : Continuous decomp.projection
  [lcM : LocallyCompactSpace M]
  dm : Measure M
  [haarM : dm.IsHaarMeasure]
  chart : ParabolicChart (TwistedSpace.ofAut (MulEquiv.refl H.toSubgroup))
    (TwistedSpace.ofAut (MulEquiv.refl M))
  inclusion : ∀ m, chart.i m = m.val
  embedding : ∀ m, chart.j m = m.val
  radical : chart.U = U
  openK : IsOpen (chart.K : Set H.toSubgroup)
  cover : ∀ h : H.toSubgroup, ∃ (m : M) (u : U) (k : chart.K), h = m.val * u.val * k.val
  iwasawa : chart.Iwasawa (L.haar.comap H.toSubgroup.subtype) dm
  half : ∀ m : M, (chart.root m : ℂ) =
    (HaarModulus.closedHalfCharacter U closedU M decomp.levi_le_normalizer m : ℂˣ)

namespace Cut
variable {H : OpenSubgroup L.X} (C : Cut L H)

attribute [local instance] Cut.lcM Cut.haarM

/-- Full test restricted to the group of induction. -/
def test (L : LocalGroup) (H : OpenSubgroup L.X) :
    SchwartzBruhat L.X →ₗ[ℂ] SchwartzBruhat H.toSubgroup :=
  SchwartzBruhat.restrictClosed H.isClosed

def measure (L : LocalGroup) (H : OpenSubgroup L.X) := L.haar.comap H.toSubgroup.subtype

instance haar (L : LocalGroup) (H : OpenSubgroup L.X) : (measure L H).IsHaarMeasure :=
  Measure.IsHaarMeasure.comap (mH := inferInstance) L.haar (f := H.toSubgroup.subtype)
    H.isOpen.isOpenEmbedding_subtypeVal

/-- Restriction of the selected admissible irreducible model. -/
def model (L : LocalGroup.{g}) (H : OpenSubgroup L.X) (π : L.Irr.{g,r}) :
    SmoothRep.{0,g,r} ℂ H.toSubgroup :=
  SmoothRep.of ((L.model π).representation.comp H.toSubgroup.subtype)
    (isSmooth_comp _ continuous_subtype_val (L.model π).isSmooth)

/-- The inverse square root of the radical modulus enters the Jacquet action. -/
def jacquet (π : L.Irr.{g,r}) : SmoothRep.{0,g,r} ℂ C.M :=
  letI := C.lc
  letI := C.na
  (jacquetFunctor C.decomp C.closedU).obj (model L H π)

/-- The positive square root enters smooth induction. -/
def induce (σ : SmoothRep.{0,g,r} ℂ C.M) : SmoothRep.{0,g,max g r} ℂ H.toSubgroup :=
  letI := C.lc
  letI := C.na
  (normalizedInductionFunctor C.decomp C.closedU).obj σ

/-- Average over the compact subgroup after integrating over the radical. -/
def constant : SchwartzBruhat L.X →ₗ[ℂ] SchwartzBruhat C.M :=
  letI := C.sc
  (C.chart.constantTest 1 (by exact continuous_const)).comp (test L H)

def leviTrace (σ : SmoothRep.{0,g,r} ℂ C.M) (h : IsAdmissible σ.representation) :
    Distribution C.M :=
  Character.distribution C.dm σ.representation h

def inducedTrace (σ : SmoothRep.{0,g,r} ℂ C.M)
    (h : IsAdmissible (C.induce σ).representation) : Distribution L.X :=
  letI := C.lc
  (Character.distribution (measure L H) (C.induce σ).representation h).comp (test L H)

end Cut

/-- Distribution form of the normalized induction character formula in the
measure convention of the chosen parabolic chart. -/
def InductionCharacterStatement : Prop :=
  ∀ {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)
    (σ : SmoothRep.{0,g,r} ℂ C.M) (h : IsAdmissible σ.representation)
    (hi : IsAdmissible (C.induce σ).representation) (f : SchwartzBruhat L.X),
    C.inducedTrace σ hi f = C.leviTrace σ h (C.constant f)

end Langlands.Endoscopy.Classification.LocalGroup
