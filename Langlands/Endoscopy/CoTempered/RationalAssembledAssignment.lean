import Langlands.Endoscopy.CoTempered.RationalAssembledMate
import Langlands.Endoscopy.CoTempered.RationalAssembledImages

/-! # Assembled opposite induction with the specified Levi extension -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
open GroupScheme Group.RelativeWeylIndexing Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted Aubert.Twisted.IndexTwo Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G} {M : Subgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {E : RationalRealization F K.toSubgroup} {R Q : IndexTwo.Parabolic K M}
    (P : E.OppositeChart R Q) (D : IndexTwo K.toSubgroup)
    {A Y : SmoothRep.{0,u,max (u+1) v} ℂ M}

include D P in
theorem standardFinite (hA : A.HasFiniteLength) :
    (SmoothRep.restrictSubgroup K.toSubgroup (R.ind A)).HasFiniteLength := by
  let := D.normal
  let := D.finiteIndex
  exact SmoothRep.restrictSubgroup_preservesFiniteLength K.toSubgroup _
    (R.preservesFiniteLength P.data.induction_preservesFiniteLength.{u,v} A hA)

include D P in
theorem oppositeFinite (hA : A.HasFiniteLength) :
    (SmoothRep.restrictSubgroup K.toSubgroup (Q.ind A)).HasFiniteLength := by
  let := D.normal
  let := D.finiteIndex
  exact SmoothRep.restrictSubgroup_preservesFiniteLength K.toSubgroup _
    (Q.preservesFiniteLength P.data.oppositeInduction_preservesFiniteLength.{u,v} A hA)

variable {D} (hε : D.ε ∈ M)
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    [LocallyCompactSpace (K.toSubgroup.subgroupOf M)] [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    {W : (D.levi M hε).TerminalData P.pairLevi.chart.Roots} (l : P.pairLevi.Matches W.family)

private def assign (z : ℂ)
    (f : (SmoothRep.finiteLengthProperty.{u,max (u+1) v} M).ι ⋙
        normalizedInductionFunctor Q.dec Q.closed ⋙ m.assembled.{u,v} ≅
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} M).ι ⋙ l.assembled.{u,v} ⋙
        normalizedInductionFunctor R.dec R.closed ⋙ D.signTwist z C.isOpen)
    (hA : A.HasFiniteLength) (δ : M →* ℂˣ) (hδ : K.toSubgroup.subgroupOf M ≤ δ.ker)
    (e : (l.assembled.{u,v}.obj A).representation.Equiv (twist δ Y.representation)) :
    E.AssembledComparison C (D.comparisonCharacter hε δ z) (Q.ind A) (R.ind Y) where
  matchesFamily := m
  source := P.oppositeFinite.{u,v} D hA
  trivial := D.comparisonCharacter_trivial hε δ z
  openKernel := D.comparisonCharacter_open hε δ z
  iso := f.app ⟨A, hA⟩ ≪≫ R.indAssignedIso D hε δ hδ z e

local notation "i₀" => E.chart.i
local notation "ν₀" => E.chart.ν
local notation "hG" => E.chart.reductive
local notation "hi" => E.chart.maximal
local notation "hν" => E.chart.generic
local notation "L" => Standard.leviScheme i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "iL" => Standard.leviTorusHom i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "bK" => leviRationalPointHomeomorph i₀ ν₀ P.s
attribute [local instance] rationalFaceLeviAffine rationalFaceLeviTopology

/-- Use the specified full Levi model. The comparison on the whole induction
has the product of the exterior and lifted Levi characters. -/
def assignedAssembledMate (hA : A.HasFiniteLength) (δ : M →* ℂˣ)
    (hδ : K.toSubgroup.subgroupOf M ≤ δ.ker)
    (e : (l.assembled.{u,v}.obj A).representation.Equiv (twist δ Y.representation)) :
    letI : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
    letI : LinearOrder (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootOrder
    letI : LocallyCompactSpace (RationalPoint F (L).X) := P.pairLevi.chart.lc
    letI : NonarchimedeanGroup (RationalPoint F (L).X) := P.pairLevi.chart.nonarchimedean
    letI := canonicalWeylFintype hG i₀ hi ν₀ hν
    letI : Mono (iL).hom.hom.left := P.pairLevi.chart.mono
    letI : Fintype (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootFintype
    ∀ (n : Group.RelativeWeyl.normalizer (torusPoints i₀))
      (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i₀ hi ν₀ hν) P.s)
      (H : rationalFaceAction hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard)
      (_g : C.action.a = H.outer.a) (_w : W.action.a = H.inner.a)
      (_vP : LeviCompatibility (parabolic i₀ ν₀ P.s) (unipotent i₀ ν₀ P.s) bK H.outer.θ H.inner.θ)
      (_hθ : ∀ x, E.equiv (H.outer.θ x) = D.conjugation (E.equiv x)),
    E.AssembledComparison C (D.comparisonCharacter hε δ
      (rationalExteriorSign hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard H)) (Q.ind A) (R.ind Y) := by
  intro n hn H g w vP hθ
  exact P.assign.{u,v} hε m l _ (P.assembledMate.{u,v} hε m l n hn H g w vP hθ) hA δ hδ e

end Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
