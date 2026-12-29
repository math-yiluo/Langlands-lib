import Langlands.Endoscopy.CoTempered.StarHeadRestriction
import Langlands.Endoscopy.CoTempered.AubertGLReflectionStatement
import Langlands.Representation.Classification.SingletonSegmentSocle
import Langlands.LocalField.PadicBridge

/-! # The two reflected ends of a cuspidal line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GeneralLinear PadicField.TopologicalData AubertLevi
universe u r

namespace StarLinearSegment
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData) {n : ℕ}

/-- Record the precise segment of a head, up to transport of its GL rank. -/
def Realizes (Δ : Segment.{r,u} T) (S : letI := T.topology
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier)) : Prop :=
  letI := T.topology
  ∃ h : n = Δ.degree, T.IsSegmentHead Δ ((Derivative.generalLinearRankCast T h).obj S)

/-- The cuspidal datum of an actual supercuspidal representation. -/
def line (hn : 0 < n) (A : letI := T.topology
    SupercuspidalRep.{u,r} (F := F.Carrier) (n := n)) : CuspidalDatum.{r,u} T :=
  letI := T.topology
  ⟨n,hn,A.isoClass⟩

end StarLinearSegment
open StarLinearSegment

/-- The two actual actions give the singleton heads at opposite real
exponents, using the same cuspidal datum. -/
def StarSegmentLinesStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData),
    letI := T.topology
    ∀ {n : ℕ} (hn : 0 < n) (A : SupercuspidalRep.{u,max u r} (F := F.Carrier) (n := n))
      (c : F.Carrier ≃+* F.Carrier) (hc : Continuous c) (hc' : Continuous c.symm),
    let a := dualAction n c hc hc'
    Nonempty (A.obj.representation.Equiv (SmoothRep.pullback a A.obj).representation) →
    ∀ (S : SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier)) (s : ℝ),
    IsDetTwist T.toLocalFieldData S.representation A.obj.representation s →
    let b := line T hn A
    Realizes T (T.singletonSegment (b.twist s)) S ∧
    Realizes T (T.singletonSegment (b.twist (-s))) (SmoothRep.pullback a S)

end Langlands.Endoscopy.CoTempered
