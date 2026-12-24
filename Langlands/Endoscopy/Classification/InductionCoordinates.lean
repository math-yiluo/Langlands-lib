import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Endoscopy.SimultaneousTransfer.OrdinaryInductionTrace
import Langlands.Representation.Hecke.CornerTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Twist.AdmissibilityProof

/-! # Product Levi coordinates for normalized parabolic induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification.ParabolicModel
open MeasureTheory HarmonicAnalysis SimultaneousTransfer Aubert.General
universe g r
variable {L : LocalGroup.{g}} {Y : Type g} [Group Y] [TopologicalSpace Y]
  {V : Type r} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Y V}

/-- An open subgroup of the parabolic pulls back to an open subgroup along
its continuous Levi section. This controls all fixed spaces of the inflation. -/
theorem admissible_inflate (P : ParabolicModel L.X Y) (h : IsAdmissible ρ) :
    IsAdmissible (ρ.comp P.project) := by
  refine ⟨isSmooth_comp P.project P.contProject h.1, ?_⟩
  intro K
  let J := K.comap P.lift P.contLift
  have hle : fixedVectors (ρ.comp P.project) K.toSubgroup ≤ fixedVectors ρ J.toSubgroup := by
    intro v hv y
    have e := hv ⟨P.lift y, y.property⟩
    change ρ (P.project (P.lift y)) v = v at e
    rw [P.section_eq] at e
    exact e
  have := h.2 J
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Compact quotient and the open kernel of the half-modulus give admissibility. -/
theorem admissible_ind (P : ParabolicModel L.X Y)
    (hc : CompactSpace (Induction.LeftQuotient P.P)) (h : IsAdmissible ρ) :
    IsAdmissible (P.ind ρ) :=
  Induction.smoothInduced_isAdmissible_of_compactSpace P.P _
    ((isAdmissible_twist_iff P.half.toMonoidHom _ P.half.isOpen_ker).mpr (P.admissible_inflate h))

variable [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y]
  [NonarchimedeanGroup L.X]

/-- Geometric identification of the Levi of an ordinary parabolic chart with
the specified inducing group. The two Haar measures on the Levi correspond. -/
structure Coordinates (P : ParabolicModel L.X Y) (dy : Measure Y) where
  compact : CompactSpace (Induction.LeftQuotient P.P)
  M : Subgroup L.X
  U : Subgroup L.X
  decomp : IsSemidirectDecomposition P.P M U
  closedU : IsClosed (U : Set L.X)
  unimodular : IsUnimodularModulus U closedU
  [lcM : LocallyCompactSpace M]
  chart : ParabolicChart (TwistedSpace.ofAut (MulEquiv.refl L.X))
    (TwistedSpace.ofAut (MulEquiv.refl M))
  inclusion : ∀ m, chart.i m = m.val
  embedding : ∀ m, chart.j m = m.val
  radical : chart.U = U
  dm : Measure M
  [haarM : dm.IsHaarMeasure]
  iwasawa : chart.Iwasawa L.haar dm
  root : ∀ m : M, (chart.root m : ℂ) =
    (HaarModulus.closedHalfCharacter U closedU M decomp.levi_le_normalizer m : ℂˣ)
  e : M ≃ₜ* Y
  preserves : MeasurePreserving e dm dy
  project : ∀ q, P.project q = e (decomp.projection q)
  half : P.half.toMonoidHom = HaarModulus.closedHalfCharacter U closedU P.P decomp.le_normalizer

namespace Coordinates
variable {P : ParabolicModel L.X Y} {dy : Measure Y} (C : P.Coordinates dy)
attribute [local instance] lcM haarM

/-- The normalized constant term written on the inducing group. -/
def constant [SecondCountableTopology L.X] (f : SchwartzBruhat L.X) : SchwartzBruhat Y :=
  Hecke.TestFunction.pullback C.e.symm.toHomeomorph (C.chart.constantTest 1 continuous_const f)

omit [IsTopologicalGroup Y] [BorelSpace Y] in
theorem constant_apply [SecondCountableTopology L.X] (f : SchwartzBruhat L.X) (y : Y) :
    C.constant f y = C.chart.constant 1 f (C.e.symm y) := rfl

/-- The actual induced trace follows from the ordinary normalized character
formula by the two coordinate comparisons. -/
theorem trace [SecondCountableTopology L.X] [LocallyCompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [dy.IsHaarMeasure]
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,r})
    (h : IsAdmissible ρ) (f : SchwartzBruhat L.X) :
    ∀ hi : IsAdmissible (P.ind ρ), Character.distribution L.haar (P.ind ρ) hi f =
      Character.distribution dy ρ h (C.constant f) := by
  have hm := isAdmissible_comp_continuousMulEquiv ρ C.e h
  let A := SmoothRep.of (ρ.comp C.e.toMonoidHom) hm.1
  have eq : twist P.half.toMonoidHom (ρ.comp P.project) =
      inducingRepresentation C.decomp C.closedU A := by
    rw [C.half]
    have hp : ρ.comp P.project = A.representation.comp C.decomp.projection := by
      apply MonoidHom.ext
      intro q
      change ρ (P.project q) = ρ (C.e (C.decomp.projection q))
      rw [C.project]
    rw [hp]
  unfold ind Induction.normalizedSmoothInduced
  rw [eq]
  intro hi
  refine (ord C.decomp C.closedU C.unimodular C.chart L.haar C.dm C.inclusion C.embedding
    C.radical C.iwasawa C.root A hm hi f
    (Hecke.TestFunction.pullback C.e.toHomeomorph (C.constant f)) ?_).trans
    (Character.distribution_pullback C.e C.dm dy C.preserves ρ h hm (C.constant f))
  intro m
  change C.constant f (C.e m) = _
  rw [constant_apply, C.e.symm_apply_apply]

end Coordinates
end Langlands.Endoscopy.Classification.ParabolicModel
