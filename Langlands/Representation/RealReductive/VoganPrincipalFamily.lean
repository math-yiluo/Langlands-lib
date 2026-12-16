import Langlands.Representation.RealReductive.VoganPrincipalLine
import Langlands.Representation.RealReductive.VoganStandardDirectSum
import Langlands.Representation.RealReductive.VoganBottomLabels
import Langlands.Representation.RealReductive.VoganRefinedTransport
import Langlands.Representation.RealReductive.VoganAlignedChamber
import Langlands.Representation.RealReductive.VoganCuspidalComparisonStatement

/-! # Standard induction of the constituents of the inducing principal series -/

noncomputable section
namespace Langlands.RealReductive
open Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCharacterData.HasThetaStableData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} (h : γ.HasThetaStableData Q P δ ν)

/-- Simultaneous choices of the inducing decomposition, its standard inductions
and the standard induction of the entire principal series. -/
structure PrincipalFamily where
  n : ℕ
  inducing : Fin n → ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair
  total : ModuleRep.{v,u,max u v w} R.harishChandraPair
  pieces : Fin n → ModuleRep.{v,u,max u v w} R.harishChandraPair
  decomposition : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν (principalModule.{u,v,w} h) inducing
  standard : Q.IsStandardInduction (principalModule.{u,v,w} h) total
  summands : ∀ a, Q.IsStandardInduction (inducing a) (pieces a)
  sum : IsPairModuleDirectSum total pieces

theorem principalFamily_nonempty : Nonempty (PrincipalFamily.{u,v,w} h) := by
  obtain ⟨n,Z,hi⟩ := principal_decomposition.{u,v,w} h
  have hs : IsPairModuleDirectSum (principalModule.{u,v,w} h) Z := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs⟩ := hi
    exact hs
  obtain ⟨X,Y,hx,hy,hs'⟩ := VoganThetaParabolic.exists_standard_directSum (Q := Q) hs
  exact ⟨⟨n,Z,X,Y,hi,hx,hy,hs'⟩⟩

/-- A fixed family for any theta-stable datum. -/
def principalFamily : PrincipalFamily.{u,v,w} h :=
  Classical.choice (principalFamily_nonempty h)

namespace PrincipalFamily
variable {h} (F : PrincipalFamily.{u,v,w} h)

theorem derived : IsDerivedRightAdjointValue (Q.mixedMap P) Q.degree (principalLine.{u,v,w} h)
    F.total := (standard_principal_iff.{u,v,w,max u v w} h _).mp F.standard

/-- Compact occurrence and multiplicity conditions on this particular family. -/
structure BottomConditions : Prop where
  covered : ∀ a, ∃ μ : VoganCompactType.{u,v,0} Q.levi.group,
    γ.IsFineCompactLabel Q P δ ν μ ∧ μ.OccursIn (F.inducing a)
  multiplicity : ∀ μ : VoganCompactType.{u,v,0} Q.levi.group, γ.IsFineCompactLabel Q P δ ν μ →
    Module.finrank ℂ (Q.compactBottom μ F.total) = 1
  survival : ∀ μ : VoganCompactType.{u,v,0} Q.levi.group, γ.IsFineCompactLabel Q P δ ν μ →
    ∀ a, μ.OccursIn (F.inducing a) → Q.compactBottom μ (F.pieces a) ≠ ⊥
  separation : ∀ (μ μ' : VoganCompactType.{u,v,0} Q.levi.group) (τ : VoganCompactType.{u,v,0} R),
    γ.IsFineCompactLabel Q P δ ν μ → γ.IsFineCompactLabel Q P δ ν μ' → τ.OccursIn F.total →
    Q.HasCompactBottom μ τ → Q.HasCompactBottom μ' τ → μ.IsEquivalent μ'

theorem refined (hb : F.BottomConditions) : γ.IsRefinedStandardDecomposition F.total F.pieces :=
  γ.refined_of_compactBottom F.decomposition F.standard F.summands F.sum
    hb.covered hb.multiplicity hb.survival hb.separation

end PrincipalFamily
end VoganCharacterData.HasThetaStableData

open VoganCharacterData.HasThetaStableData

/-- Reduce the comparison for arbitrary cuspidal summands to changing the
polarization of a derived line and to properties of the aligned standard family. -/
theorem cuspidalComparison_of_alignedFamily
    (changeLine : ∀ (γ : VoganCharacterData R) (P : ParabolicPair R) (ν : P.ComplexDual)
      (hv : γ.HasSplitExponent P.splitPart ν)
      (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0)
      (D : VoganCharacterData.CuspidalPresentation.{u,v,max v w} γ P)
      (X : ModuleRep.{v,u,max v w} R.harishChandraPair),
      IsDerivedRightAdjointValue (P.cuspidalMap D.borel) D.borel.degree
        (P.cuspidalInput ν D.borel D.line) X →
      IsDerivedRightAdjointValue (γ.thetaParabolic.mixedMap (γ.alignedPair P hv.choose))
        γ.thetaParabolic.degree (principalLine.{u,v,w} (γ.alignedPair_data P hv.choose ν hv hn)) X)
    (family : ∀ (γ : VoganCharacterData R) (P : ParabolicPair R) (ν : P.ComplexDual)
      (hv : γ.HasSplitExponent P.splitPart ν)
      (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0),
      ∃ F : PrincipalFamily.{u,v,w} (γ.alignedPair_data P hv.choose ν hv hn),
        F.BottomConditions ∧ ∀ a, (F.pieces a).IsIndecomposable) :
    VoganCuspidalComparisonStatement.{u,v,w} R := by
  intro _ P δ ν hc d S γ h
  obtain ⟨D,hd⟩ := d.full_presentation h hc
  have hv := d.full_hasSplitExponent h.1
  obtain ⟨F,hb,hi⟩ := family γ d.fullParabolic d.fullExponent hv d.full_nonpositive
  have hm := changeLine γ d.fullParabolic d.fullExponent hv d.full_nonpositive D _ hd
  exact S.refined_of_equivalent (F.refined hb) hi (hm.equivalent F.derived)

end Langlands.RealReductive
