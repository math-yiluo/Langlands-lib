import Langlands.Endoscopy.CoTempered.RationalMatchedAction

/-! # The full comparison in matched rational charts -/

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
    [LocallyCompactSpace (K.toSubgroup.subgroupOf M)] [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    {E : RationalRealization F K.toSubgroup} {R Q : IndexTwo.Parabolic K M}
    (P : E.OppositeChart R Q) {D : IndexTwo K.toSubgroup} (hε : D.ε ∈ M)
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    {W : (D.levi M hε).TerminalData P.pairLevi.chart.Roots} (l : P.pairLevi.Matches W.family)

local notation "i₀" => E.chart.i
local notation "ν₀" => E.chart.ν
local notation "hG" => E.chart.reductive
local notation "hi" => E.chart.maximal
local notation "hν" => E.chart.generic
local notation "L" => Standard.leviScheme i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "iL" => Standard.leviTorusHom i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "bK" => leviRationalPointHomeomorph i₀ ν₀ P.s
attribute [local instance] rationalFaceLeviAffine rationalFaceLeviTopology


private def liftLongest :
    letI := canonicalWeylFintype hG i₀ hi ν₀ hν
    {n : Group.RelativeWeyl.normalizer (torusPoints i₀) //
      QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i₀ hi ν₀ hν) P.s} := by
  letI := canonicalWeylFintype hG i₀ hi ν₀ hν
  let h := QuotientGroup.mk_surjective (longestRep (canonicalCoxeterSystem hG i₀ hi ν₀ hν) P.s)
  exact ⟨h.choose, h.choose_spec⟩

/-- The roots outside the image of the conjugated Levi basis. -/
def exterior : Finset E.chart.Roots :=
  letI : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
  letI : LinearOrder (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootOrder
  letI : LocallyCompactSpace (RationalPoint F (L).X) := P.pairLevi.chart.lc
  letI : NonarchimedeanGroup (RationalPoint F (L).X) := P.pairLevi.chart.nonarchimedean
  letI := canonicalWeylFintype hG i₀ hi ν₀ hν
  letI : Mono (iL).hom.hom.left := P.pairLevi.chart.mono
  letI : Fintype (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootFintype
  exteriorRoots (rationalFaceComparison hG i₀ ν₀ hi hν P.s P.liftLongest.val
    P.liftLongest.property P.ζ P.standard).e

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
include m l in
theorem exterior_stable : P.exterior.map C.action.a.toEmbedding = P.exterior := by
  let _ : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
  let _ : LinearOrder (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootOrder
  let _ : LocallyCompactSpace (RationalPoint F (L).X) := P.pairLevi.chart.lc
  let _ : NonarchimedeanGroup (RationalPoint F (L).X) := P.pairLevi.chart.nonarchimedean
  let _ : Fintype (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootFintype
  let H := P.matchedAction hε m l P.liftLongest.val P.liftLongest.property
  exact map_exteriorRoots _ H.inner.a H.outer.a H.roots

/-- Opposite induction and full duality on all finite-length coefficients,
with the component character determined by the chart. -/
def matchedMate :
    (SmoothRep.finiteLengthProperty.{u,max (u+1) v} M).ι ⋙
        normalizedInductionFunctor Q.dec Q.closed ⋙ m.assembled.{u,v} ≅
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} M).ι ⋙ l.assembled.{u,v} ⋙
        normalizedInductionFunctor R.dec R.closed ⋙
        D.signTwist (orientationSign C.action.a P.exterior) C.isOpen :=
  P.assembledMate.{u,v} hε m l P.liftLongest.val P.liftLongest.property
    (P.matchedAction hε m l P.liftLongest.val P.liftLongest.property)
    rfl rfl (P.matchedStandard hε m l) m.chartAction_apply

variable {A Y : SmoothRep.{0,u,max (u+1) v} ℂ M}

/-- The comparison with a chosen full Levi dual and its quotient character. -/
def matchedAssignment (hA : A.HasFiniteLength) (δ : M →* ℂˣ)
    (hδ : K.toSubgroup.subgroupOf M ≤ δ.ker)
    (e : (l.assembled.{u,v}.obj A).representation.Equiv (twist δ Y.representation)) :
    E.AssembledComparison C (D.comparisonCharacter hε δ (orientationSign C.action.a P.exterior))
      (Q.ind A) (R.ind Y) where
  matchesFamily := m
  source := P.oppositeFinite.{u,v} D hA
  trivial := D.comparisonCharacter_trivial hε δ _
  openKernel := D.comparisonCharacter_open hε δ _
  iso := (P.matchedMate.{u,v} hε m l).app ⟨A,hA⟩ ≪≫ R.indAssignedIso D hε δ hδ _ e

/-- The center-corrected full comparison in the matched charts. -/
def matchedCenter (hA : A.HasFiniteLength) (Z : CenterRanks)
    (e : (l.assembled.{u,v}.obj A).representation.Equiv
      (twist ((Z.levi C.action.a P.exterior).correction (D.levi M hε)) Y.representation)) :
    E.AssembledComparison.{u,v} C (Z.correction D) (Q.ind A) (R.ind Y) :=
  let Z' := Z.levi C.action.a P.exterior
  (P.matchedAssignment.{u,v} (A := A) (Y := Y) hε m l hA _ (Z'.trivial_on _) e).atCenter Z
    (Z.comparisonCharacter_eq D hε C.action.a C.square P.exterior (P.exterior_stable hε m l) _ rfl)

end Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
